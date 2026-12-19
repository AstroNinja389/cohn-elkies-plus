# Source of the two external Lean arguments

The modules named `OpenMetric*` and `OpenCE*` adapt parts of
[OpenAI, *Ten Proofs*](https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6).
They are distributed under the [Apache License 2.0](LICENSE).
The original copyright and attribution notices for the sphere packing
code are retained in the files. The license here applies to the adapted
upstream files. These are source ports to the same Lean and Mathlib
versions as the rest of the certificate. No precompiled proof from
another toolchain is used.

| Original file | SHA-256 of the downloaded source |
| --- | --- |
| [MetricCodes.lean](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean) | `f8b2b1b59f094005f37f34a746f30a2aa3afb6341d63151ee4f602758731eb32` |
| [SpherePacking.lean](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/SpherePacking.lean) | `5e8a4d4ffa0c3b8c488f99ecedc43943dff63513d65bd5bd70d5e33beccc2c0f` |

## The spherical code construction

The file headers in `OpenMetric*` give the original line ranges. The port
retains the matrix construction, the asymptotic dimension estimate and
the existence of the graphs for strictly interlacing parameters. There
is one important change to the statement. In [OpenMetric05](OpenMetric05.lean),
`FixedLevelHierarchyCodeBound` denotes the existence of the actual graphs
with a spectral gap and the specified dimension quotient. This is the
input called `hboxes` around lines 55252–55275 of the original source.
The original proof converts these data into a bound for one spherical
code. We need the data themselves, so the port omits that final conversion
at line 106657. The construction leading to the graphs is retained.

[StrongOrbitInput](StrongOrbitInput.lean) and
[StrongOrbitGraph](StrongOrbitGraph.lean) prove the additional passage
to a continuous kernel that can be used simultaneously on two codes.
[StrongOrbitWeights](StrongOrbitWeights.lean) identifies the weights
of our finite rational functions with the Lagrange weights in the
matrix construction. [StrongOrbitCertificate](StrongOrbitCertificate.lean)
uses only positive levels. In selecting a sufficiently large index in
a convergent sequence one can impose this condition at the same time.

## The Cohn–Elkies comparison

The modules `OpenCE00` through `OpenCE09` use the part of
`SpherePacking.lean` through the proof that the radial linear programming
bound has root limit $\sqrt{e/(2\pi)}$. The suffixes A, B and so on
indicate consecutive pieces of the source range in the header.
[OpenCEOrth](OpenCEOrth.lean) supplies the orthogonal group and its Haar
probability measure, also used in [StrongOrbitHaar](StrongOrbitHaar.lean).
[OpenCEFull](OpenCEFull.lean) extracts the unrestricted program and the
radialization argument from the last part of the source. It proves
`PackingBounds.fullLinearProgram_eq_radial`. We omit the separate geometric
proof of the classical packing bound and the decimal approximation of
the binary exponent.

The port splits the original files into modules, narrows imports,
restores namespaces and local notation at module boundaries, updates
renamed Mathlib operations and makes implicit arguments and several
calculation steps explicit. Each module has an axiom check. The checks
on the final theorems include their transitive proof dependencies.
