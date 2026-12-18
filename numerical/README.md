# Numerical certificate for the four-point argument

The scripts use Python's standard library and work with integers or rational interval endpoints. The printed decimal values summarize comparisons made before rounding for display. Use the [commands in the repository overview](../README.md#reproducing-the-checks) with assertions enabled.

## Order of the calculations

1. [Geometry](single_contour_geometry_20261218.py) checks the scalar estimates of the four-center comparison in §3 and Appendix A, the elliptic remainder at the endpoints in Appendix B, and the cancellation estimate in §6. On $3.64\le s\le6.25$ it checks both affine functions using 522 intervals of length $0.005$. Each lower bound includes the error in linear interpolation obtained from the second derivative. [Output](../reports/geometry.txt).
2. [Rectangle](single_contour_rectangle_20261218.py) uses the two affine bounds at depth $1/2$. It checks the harmonic estimates on the sides at $s=4.3$ and $s=5.3$ and the integral of the boundary data in §7. [Output](../reports/rectangle.txt).
3. [Density](single_contour_density_20261218.py) checks the estimates for the perturbation, the stationary point of the Fourier integral and the tail in §§8–9. The lower bound for the exponent on the physical side is $0.434H_*>4.318\cdot10^{-11}$. The comparison requires $2D+6.5\cdot10^{-14}=4.3065\cdot10^{-11}$. [Output](../reports/density.txt).

[Quantitative.lean](../lean/Quantitative.lean) independently proves the last strict comparison and the implications of the analytic estimates. The Python calculations and the Lean proofs are separate. No script infers the geometric or analytic hypotheses from a list of sphere centers.
