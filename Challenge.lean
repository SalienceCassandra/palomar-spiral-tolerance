module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Sharp tolerance for three observations of a four-arm spiral

Use real coordinates (angle, log-radius). For a slope k the windings
are the lines y = k(t + 2πm) with m an integer. Place three probes
at (0, 0), (π, 15π/4) and (0, 2π). Translate all three by (t, y).
A probe passes at tolerance e if two or more distinct arms have a
winding within distance e of its translated position. The arms can
differ from probe to probe. Distances are measured in this chart.

How far can a translation passing all three tests be from a reference
lattice point? The four statements give the entire acceptance region
below a critical tolerance, the best simultaneous coordinate bounds,
a witness attaining them and a counterexample at the critical value.
-/

@[expose] public section

noncomputable section
namespace ElasticSpiral.Distance
open Real

/-- For a positive slope k, a nearest winding to (t, y). Half-turn ties round up. -/
def winding (k t y : ℝ) : ℤ := ⌊(y - k * t + π * k) / (2 * π * k)⌋

/-- Vertical error relative to the selected line y = k(t + 2πm). -/
def residual (k t y : ℝ) : ℝ :=
  (y - k * t + π * k) - (2 * π * k) * winding k t y - π * k

/-- Distance to the nearest winding of slope k in the (angle, log-radius) chart. -/
def distance (k t y : ℝ) : ℝ := |residual k t y| / √(1 + k^2)

end ElasticSpiral.Distance

namespace ElasticSpiral.Crossing

/-- Membership in the spiral of slope `k` after allowing every integer winding. -/
def onArm (k t y : ℝ) : Prop := ∃ m : ℤ, y = k * (t + 2 * Real.pi * m)

/-- Common crossings of the four slopes in the experiment. -/
def allFour (t y : ℝ) : Prop :=
  onArm (1/2) t y ∧ onArm (3/4) t y ∧ onArm 1 t y ∧ onArm (5/4) t y

/-- Reference lattice with steps 2π in angle and 30π in log-radius. -/
def lattice (t y : ℝ) : Prop :=
  ∃ z w : ℤ, t = 2 * Real.pi * z ∧ y = 2 * Real.pi * 15 * w

end ElasticSpiral.Crossing

namespace ElasticSpiral.Second
open ElasticSpiral.Distance

/-- Second smallest of four arguments, counting ties with multiplicity. -/
def second (a b c d : ℝ) : ℝ :=
  min (max a b) (min (max a c) (min (max a d)
    (min (max b c) (min (max b d) (max c d)))))

/-- The second smallest of the four arm distances, counting ties. -/
def score (t y : ℝ) : ℝ :=
  second (distance (1/2) t y) (distance (3/4) t y) (distance 1 t y) (distance (5/4) t y)

end ElasticSpiral.Second

namespace ElasticSpiral.Robust
open ElasticSpiral.Second ElasticSpiral.Crossing Real

/-- After translation by (t, y), at least two arms lie within e at each of three sites. -/
def accepted (t y e : ℝ) : Prop :=
  score t y ≤ e ∧ score (t + π) (y + 15*π/4) ≤ e ∧ score t (y + 2*π) ≤ e

/-- A displacement inside one strip of perpendicular half-width e. -/
def strip (k x z e : ℝ) : Prop := |z-k*x| ≤ e*√(1+k^2)

/-- All four strips about the origin. -/
def polygon (x z e : ℝ) : Prop :=
  strip (1/2) x z e ∧ strip (3/4) x z e ∧ strip 1 x z e ∧ strip (5/4) x z e

/-- The exact angular amplification factor. -/
def angleFactor : ℝ := 4/3 * (√(1+(1/2 : ℝ)^2) + √(1+(5/4 : ℝ)^2))

/-- The exact log-radius amplification factor. -/
def heightFactor : ℝ := 5/3 * √(1+(1/2 : ℝ)^2) + 2/3 * √(1+(5/4 : ℝ)^2)

/-- First common tolerance at which an accepted translation can violate the angular bound. -/
def cutoff : ℝ := 2*π / (4*√5+15+√41)

/-- Below the cutoff, the accepted translations form exactly the lattice translates of one polygon. -/
theorem sharp_geometry {t y e : ℝ} (s : e < cutoff) :
    accepted t y e ↔ ∃ u v, lattice u v ∧ polygon (t-u) (y-v) e := by
  sorry

/-- Sharp coordinate error bounds on the full open range. -/
theorem full_bounds {t y e : ℝ} (h : accepted t y e) (s : e < cutoff) :
    ∃ u v, lattice u v ∧ |t-u| ≤ angleFactor*e ∧ |y-v| ≤ heightFactor*e := by
  sorry

/-- One accepted translation attains both sharp bounds simultaneously. -/
theorem full_sharp {e : ℝ} (he : 0 ≤ e) (s : e < cutoff) :
    accepted (angleFactor*e) (heightFactor*e) e ∧
      ∀ u v, lattice u v → angleFactor*e ≤ |angleFactor*e-u| ∧
        heightFactor*e ≤ |heightFactor*e-v| := by
  sorry

/-- The open endpoint cannot be extended. At the cutoff a shift passes
all three tests yet exceeds the best subcritical angular bound. -/
theorem cutoff_failure :
    ∃ t y, accepted t y cutoff ∧
      ∀ u v, lattice u v → angleFactor*cutoff < |t-u| := by
  sorry

end ElasticSpiral.Robust
end
