"""Rebuild the Lean modules in an empty directory using an existing installation."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
LIB = ROOT / "lean"
MODULES = (
    "Amplification", "Gram", "Ordering", "ShortClosing", "GaussianCS",
    "FiniteEnergy", "Obstruction", "Incidence", "DualTail", "Projection",
    "ShellChoice", "Exceptional", "Classes",
)
REVISION = "0c200c9b54fe785fbaeea52be8f47c60245788bc"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(*args, env=None):
    proc = subprocess.run(args, cwd=LIB, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf8", errors="replace")
    if proc.returncode:
        raise SystemExit(proc.stdout)
    return proc.stdout.strip()


def check(lean, project, modules, jobs=1):
    cache = project.resolve() / ".lake" / "packages"
    mathlib = cache / "mathlib"
    libdir = Path(".lake/build/lib/lean")
    if not (mathlib / libdir / "Mathlib").is_dir():
        raise SystemExit("Expected a project with Mathlib already built in .lake/packages.")
    actual = run("git", "-C", str(mathlib), "rev-parse", "HEAD")
    if actual != REVISION:
        raise SystemExit("Expected Mathlib " + REVISION + ", got " + actual)
    print("Mathlib", actual)
    version = run(lean, "--version")
    if "4.37.0-rc2" not in version:
        raise SystemExit("Expected Lean 4.37.0-rc2, got " + version)
    print(version)
    libs = [str(p / libdir) for p in sorted(cache.iterdir()) if (p / libdir).is_dir()]
    total = 0
    with tempfile.TemporaryDirectory(prefix=".replay-", dir=ROOT) as out:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([out] + libs))

        def verify(module):
            src = LIB / (module + ".lean")
            data = src.read_bytes()
            lines = ["Checking " + src.name + " SHA256 " + hashlib.sha256(data).hexdigest()]
            report = run(lean, "-j2", "-R", str(LIB), "-o", str(Path(out) / (module + ".olean")),
                         str(src), env=env)
            expected = len(re.findall(rb"(?m)^#print axioms ", data))
            if "sorryAx" in report or "declaration uses 'sorry'" in report:
                raise SystemExit(report)
            rows = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", report)
            if not expected or len(rows) != expected:
                raise SystemExit("Unexpected number of axiom reports for " + src.name + "\n" + report)
            for name, axioms in rows:
                deps = {a.strip() for a in axioms.split(",") if a.strip()}
                if deps - ALLOWED:
                    raise SystemExit("Unexpected axiom in " + name + ": " + axioms)
                lines.append(name + " [" + ", ".join(sorted(deps)) + "]")
            if src.read_bytes() != data:
                raise SystemExit("Source changed during compilation of " + src.name)
            return lines

        if jobs == 1:
            for module in modules:
                lines = verify(module)
                print(*lines, sep="\n", flush=True)
                total += len(lines) - 1
        else:
            # Compile independent imports concurrently in the same initially
            # empty directory. Emit exactly the serial report order.
            from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
            from graphlib import TopologicalSorter
            import sys
            names = set(modules)
            graph = TopologicalSorter()
            for module in modules:
                src = (LIB / (module + ".lean")).read_text(encoding="utf-8")
                imports = re.findall(r"(?m)^(?:public )?import (\w+)", src)
                graph.add(module, *(names.intersection(imports)))
            graph.prepare()
            results, pending, ready = {}, {}, []
            with ThreadPoolExecutor(max_workers=jobs) as pool:
                while graph.is_active():
                    ready.extend(graph.get_ready())
                    ready.sort(key=lambda name: not name.startswith("Open"))
                    while ready and len(pending) < jobs:
                        module = ready.pop(0)
                        pending[pool.submit(verify, module)] = module
                    done, _ = wait(pending, return_when=FIRST_COMPLETED)
                    for future in done:
                        module = pending.pop(future)
                        results[module] = future.result()
                        graph.done(module)
                        print(len(results), "of", len(modules), module, file=sys.stderr, flush=True)
            for module in modules:
                lines = results[module]
                print(*lines, sep="\n")
                total += len(lines) - 1
    print("Passed:", len(modules), "modules,", total, "axiom reports.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True, help="Path to the installed Lean executable")
    parser.add_argument("--mathlib-project", type=Path, required=True, help="Root of a built Lake project")
    parser.add_argument("--part", choices=("short", "quantitative", "all"), default="all")
    parser.add_argument("--jobs", type=int, default=1, help="Maximum number of simultaneous Lean processes")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    selected = (() if args.part == "quantitative" else MODULES)
    if args.part != "short":
        if args.part == "quantitative":
            selected = ("Amplification", "GaussianCS")
        selected += (
            "Quantitative", "StrongVolume", "StrongPacking", "StrongDensity",
            "StrongBound", "StrongJacobi", "StrongTheta", "StrongCertificate",
            "StrongTransfer", "StrongSpectrum", "StrongSaddle", "StrongOrigin",
            "StrongComparison", "StrongRadial", "StrongAbsolute", "StrongCurve",
            "StrongTests", "StrongScaling", "StrongWindows",
            "StrongBilinear", "StrongBlocks", "StrongFourPoint", "StrongLocal",
            "StrongMoments", "StrongLocalization", "StrongGaussianMoments",
            "StrongGroups", "StrongThetaEstimate", "StrongBoxes", "StrongPeriodic",
            "StrongMesh", "StrongRate", "StrongSubdivision", "StrongExponent",
            "StrongStationary", "StrongCounting", "StrongOffDiagonal",
            "StrongAngle", "StrongProjection", "StrongTaylor", "StrongOptimization",
            "StrongMixed",
            "StrongKernel", "StrongIncidence", "StrongTwoCodes", "StrongSpan",
            "StrongAverage", "StrongSmoothing", "StrongPolynomial",
            "StrongTruncation", "StrongLatitude", "StrongCutoff", "StrongSlice",
            "StrongMean", "StrongConditional",
            "StrongSphere", "StrongSmoothedCode", "StrongMixedIncidence",
            "StrongMomentLaw", "StrongRotation", "StrongEquator",
            "StrongExpansion",
            "StrongFrame", "StrongReflections", "StrongLaw", "StrongSurface",
            "StrongPrefactor", "StrongCodeBound", "StrongCodeLimit", "StrongMixedLimit",
            "StrongOdd", "StrongMarginal", "StrongStrip", "StrongPolarCap",
            "StrongRightAngle", "StrongSmallBall", "StrongThin", "StrongFibers",
            "StrongUniform", "StrongGramForms", "StrongPinned", "StrongGramClass",
            "StrongShellRate", "StrongSuccessive", "StrongFirstClass",
            "StrongOrthogonal", "StrongArea", "StrongResiduals", "StrongOrdered",
            "StrongAlternative", "StrongBalance", "StrongProposition",
            "StrongTangent", "StrongSecondLength", "StrongHarmonicMean",
            "StrongLogBounds", "StrongKLLine", "StrongEnvelope", "StrongLargeResidual",
            "StrongLastResidual", "StrongModel", "StrongFirstLength", "StrongFirstPayment",
            "StrongScalar", "StrongRateConstants", "StrongRates", "StrongFourCenters",
            "StrongCompression", "StrongGramTarget", "StrongGramLocal", "StrongGramCover",
            "StrongLabels", "StrongSigned", "StrongSamples", "StrongUniformClasses",
            "StrongPadding", "StrongQuadruples", "StrongGeometricTheta",
            "StrongOneList", "StrongAnnular", "StrongLens", "StrongLensVolume",
            "StrongObservation", "StrongHitCount", "StrongTranslateCount", "StrongMeanPairs",
            "StrongPhysicalPairs", "StrongThetaOrder",
            "StrongRadialWeight", "StrongRadialBins", "StrongRadialSum",
            "StrongRealTheta", "StrongThetaLoss", "StrongCancellation",
            "StrongParabola", "StrongArgument", "StrongBarrier", "StrongBarrierNumbers",
            "StrongBarrierAnalytic", "StrongBarrierSides", "StrongRectangle",
            "StrongDeformation", "StrongHolomorphicTheta", "StrongDeepCurve",
            "StrongThetaCurve", "StrongThetaEdges", "StrongShiftIntegral", "StrongPanel",
            "StrongThetaComparison", "StrongGlobalTheta", "StrongArcLoss", "StrongArcPhase",
            "StrongCentralScale", "StrongLimitingArc", "StrongCentralCurve", "StrongArcSlope",
            "StrongHyperbolicSeries", "StrongCentralQuotient", "StrongCentralDerivative",
            "StrongLocalCurve", "StrongZExpansion", "StrongPhaseDerivative",
            "StrongRadialRemainder", "StrongCentralTaylor",
            "StrongPrimitiveDomain", "StrongPathPrimitive", "StrongOpenStrip",
            "StrongStripPrimitive", "StrongHyperbolicParts", "StrongStripPositive",
            "StrongInvolution", "StrongDualPrimitive", "StrongClosedStrip", "StrongHFormula",
            "StrongHBounds", "StrongStripVariation", "StrongStripBound",
            "StrongLineDecay", "StrongLineShift", "StrongWeightFamily", "StrongFourierFamily",
            "StrongThetaOnLine", "StrongLineEstimate", "StrongTestPhysical",
            "StrongTailTangent", "StrongProfileFormula", "StrongGeometricTail",
            "StrongBothTails", "StrongShapeWindows", "StrongMakeWindows",
            "StrongConnectedDeformation", "StrongRateDomain", "StrongCentralIntegral",
            "StrongLineSymmetry", "StrongSplitIntervals", "StrongPhysicalIntegral",
            "StrongAssembly", "StrongCircularArc", "StrongCutAvoidance", "StrongMovingContour",
            "StrongSlitRatio", "StrongSlitTips", "StrongSlitAngles", "StrongSlitArc",
            "StrongSlitOrigin", "StrongConformal",
            "StrongSlitModulus", "StrongExteriorRatio", "StrongExteriorODE",
            "StrongExteriorParity", "StrongExteriorSlope", "StrongExteriorCoeff",
            "StrongExteriorExtension", "StrongExteriorMaximum", "StrongExteriorBranch",
            "StrongQBound", "StrongExteriorRays", "StrongQReflection", "StrongQMargin",
            "StrongBackground", "StrongStripKernel", "StrongIntervalDerivative",
            "StrongKernelDerivative", "StrongKernelIntegral", "StrongKernelDistances",
            "StrongKernelVertical", "StrongKernelPanel", "StrongKernelWall",
            "StrongKernelLocal", "StrongExplicitBackground",
            "StrongLocalSaddle", "StrongSaddleTail", "StrongSaddlePhase", "StrongTestSaddle",
            "StrongTestWindows", "StrongLowerAxis", "StrongAxisValue", "StrongEarlyValue",
            "StrongTestRadius", "StrongTestGain", "StrongAxisAnalytic", "StrongAxisTrig",
            "StrongAxisFormula", "StrongAxisSlope", "StrongTestCut", "StrongTestReduction",
            "StrongTaylorLine", "StrongVerticalReal", "StrongVerticalBox", "StrongVerticalTaylor",
            "StrongVerticalZ", "StrongVerticalH", "StrongVerticalPeak", "StrongVerticalTest",
            "StrongPairedCot", "StrongZPoles", "StrongPoleSum", "StrongPoleParts",
            "StrongPoleGap", "StrongZGap", "StrongPoleSlope", "StrongZSpeed",
            "StrongRPoles", "StrongPolePair", "StrongRParts", "StrongZOrder",
            "StrongRBounds", "StrongROrder", "StrongZFar", "StrongFarBound",
            "StrongZEdges", "StrongBottomSlope", "StrongStripMaximum", "StrongZSign",
            "StrongLineMirror", "StrongPhaseSlope", "StrongPhaseDrop", "StrongGlobalDrop",
            "StrongTestDecay", "StrongMainReduction",
            "StrongCauchyPair", "StrongScaledDual", "StrongScaledDisk", "StrongScaledBounds",
            "StrongKernelLower", "StrongKernelAxis", "StrongUDual", "StrongPoissonMajorant",
            "StrongPoissonMass", "StrongPoissonShallow", "StrongDualFar", "StrongMainDual",
            "StrongMainStation", "StrongDualDrop", "StrongMainRange", "StrongMainPeak",
            "StrongMainPositive",
            "StrongZetaDerivative", "StrongQDerivative", "StrongLocalLog", "StrongOriginSpeed",
            "StrongLowerDisk", "StrongLocalDual", "StrongLocalPhase", "StrongLocalCurvature",
            "StrongExtendedReal", "StrongVerticalMinimum", "StrongVerticalLoss", "StrongLocalShape",
            "StrongCutIntegral", "StrongVerticalJoins", "StrongLocalTail", "StrongSmallShift",
            "StrongShiftComparison", "StrongSmallModes", "StrongZeroSaddle", "StrongMainComplete",
            "StrongBoxGeometry", "StrongBoxCoordinates", "StrongBoxSlope", "StrongBoxComparison",
            "StrongBoxIntegral", "StrongBoxRatio", "StrongBoxEstimate", "StrongBoxSavings",
            "StrongBoxLoss", "StrongBoxShift", "StrongBoxProduct", "StrongBoxChecks",
            "StrongJet", "StrongJetBounds", "StrongJetRound", "StrongJetMul", "StrongJetInv",
            "StrongJetPowers", "StrongJetExp", "StrongJetPanel", "StrongJetConstants",
            "StrongJetPoint", "StrongJetTerms", "StrongJetRows", "StrongJetCover",
            "StrongJetChecks", "StrongCurveComplete",
            "StrongZonalField", "StrongZonalAtoms", "StrongZonalTrace", "StrongZonalRec",
            "StrongZonalStep", "StrongZonalFeature", "StrongZonalGram", "StrongZonalWeights",
            "StrongZonalQ", "StrongZonalMass", "StrongZonalDiagonal", "StrongZonalTent",
            "StrongZonalShift", "StrongZonalBand", "StrongZonalRayleigh", "StrongZonalFinite",
            "StrongZonalDimension", "StrongZonalDegree", "StrongZonalEntropy",
            "StrongZonalMargin", "StrongZonalKL", "StrongSphereReduction",
            "StrongLambertLog", "StrongLambertScale", "StrongLambertData", "StrongLambertDecay",
            "StrongLambertEndpoint", "StrongLambertCost", "StrongLambertStarts", "StrongLambertSeries",
            "StrongLambertV", "StrongLambertU", "StrongLambertRadius", "StrongLambertSelect",
            "StrongRateClosure", "StrongLambertKernel",
            "StrongLambertAxis", "StrongLambertG2", "StrongLambertDisc", "StrongLambertTransform",
            "StrongLambertMatch", "StrongLambertSwap", "StrongLambertParity", "StrongLambertSums",
            "StrongLambertNodes", "StrongLambertResolvent", "StrongLambertTelescope", "StrongLambertZeros",
            "StrongLambertCompress", "StrongLambertRoot", "StrongLambertWeights", "StrongLambertDegree",
            "StrongLambertInterlace", "StrongLambertLimits", "StrongLambertSpeed", "StrongLambertFinite",
            "StrongOrbit", "StrongOrbitNull", "StrongOrbitMotion", "StrongOrbitOverlap",
            "StrongOrbitGeneric", "StrongOrbitAxis", "StrongOrbitProjection", "StrongOrbitElimination",
            "StrongOrbitTrace", "StrongOrbitNormalization", "StrongOrbitSelection", "StrongOrbitDual",
            "StrongOrbitFeatures", "StrongOrbitMass", "StrongOrbitShift", "OpenCEOrth",
            "StrongOrbitHaar", "StrongOrbitMean", "StrongOrbitZonal", "StrongOrbitBounds",
            "StrongOrbitDivide", "StrongOrbitRatio", "StrongOrbitInput", "OpenMetric00",
            "OpenMetric01", "OpenMetric02", "OpenMetric03", "OpenMetric04",
            "OpenMetric05", "StrongOrbitGraph", "StrongOrbitRate", "StrongOrbitRational",
            "StrongOrbitWeights", "StrongOrbitPattern", "StrongOrbitCertificate", "OpenMetric06",
            "OpenMetric07", "OpenMetric08", "OpenMetric09", "OpenMetric10",
            "OpenMetric11", "OpenMetric12", "OpenMetric13", "OpenMetric14",
            "OpenMetric15",
            "OpenMetric16", "OpenMetric17", "OpenMetric18", "OpenMetric19",
            "OpenMetric20", "StrongAbsoluteTheorem", "OpenCE00", "OpenCE01A",
            "OpenCE01B", "OpenCE01C", "OpenCE01D", "OpenCE02A",
            "OpenCE02B1", "OpenCE02B2", "OpenCE02C", "OpenCE03",
            "OpenCE04", "OpenCEFull", "StrongOrbitComparison", "OpenCE05",
            "OpenCE06", "OpenCE07", "OpenCE08", "OpenCE09",
            "StrongTheorem",
        )
    check(str(args.lean.resolve()), args.mathlib_project, selected, args.jobs)
