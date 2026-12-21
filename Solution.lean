module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Winding distances and four-arm crossings

In the unwrapped plane with coordinates (angle, log-radius), an arm of
slope k consists of the parallel lines y = k(t + 2πm) for integer m.
We need the nearest such winding, distance invariance under translation
along this family, and the lattice of four-arm crossings.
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

/-- Signed vertical error on a particular winding. -/
def gap (k t y : ℝ) (m : ℤ) : ℝ := y - k * (t + 2 * π * m)

theorem residual_eq_gap (k t y : ℝ) : residual k t y = gap k t y (winding k t y) := by
  unfold residual gap
  ring

theorem residual_range {k t y : ℝ} (hk : 0 < k) :
    -(π * k) ≤ residual k t y ∧ residual k t y < π * k := by
  have p : 0 < 2 * π * k := by positivity
  have h₀ : (winding k t y : ℝ) * (2 * π * k) ≤ y - k * t + π * k :=
    (le_div_iff₀ p).mp (Int.floor_le _)
  have h₁ : y - k * t + π * k < ((winding k t y : ℝ) + 1) * (2 * π * k) :=
    (div_lt_iff₀ p).mp (Int.lt_floor_add_one _)
  unfold residual
  constructor <;> linarith only [h₀, h₁]

/-- The floor chooses a closest winding among all integers. -/
theorem nearest {k t y : ℝ} (hk : 0 < k) (m : ℤ) :
    |residual k t y| ≤ |gap k t y m| := by
  obtain ⟨h₀,h₁⟩ := residual_range (t := t) (y := y) hk
  have hb : |residual k t y| ≤ π * k := abs_le.mpr ⟨h₀, h₁.le⟩
  have p : 0 ≤ 2 * π * k := by positivity
  rcases lt_trichotomy m (winding k t y) with h|h|h
  · have hm : (m : ℝ) + 1 ≤ (winding k t y : ℝ) := by
      exact_mod_cast (show m + 1 ≤ winding k t y by omega)
    apply le_trans hb
    apply le_trans _ (le_abs_self _)
    unfold residual at h₀
    unfold gap
    linarith only [h₀, mul_le_mul_of_nonneg_left hm p]
  · rw [h, residual_eq_gap]
  · have hm : (winding k t y : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast (show winding k t y + 1 ≤ m by omega)
    apply le_trans hb
    apply le_trans _ (neg_le_abs _)
    unfold residual at h₁
    unfold gap
    linarith only [h₁, mul_le_mul_of_nonneg_left hm p]

theorem distance_nonneg (k t y : ℝ) : 0 ≤ distance k t y :=
  div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

theorem distance_eq_zero_iff {k t y : ℝ} (hk : 0 < k) :
    distance k t y = 0 ↔ ∃ m : ℤ, y = k * (t + 2 * π * m) := by
  have p : 0 < √(1+k^2) := by positivity
  unfold distance
  rw [div_eq_zero_iff, or_iff_left (ne_of_gt p), abs_eq_zero]
  constructor
  · intro h
    rw [residual_eq_gap] at h
    exact ⟨winding k t y, sub_eq_zero.mp h⟩
  · rintro ⟨m, hm⟩
    have h := nearest (t := t) (y := y) hk m
    have hzero : gap k t y m = 0 := sub_eq_zero.mpr hm
    rw [hzero, abs_zero] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

/-- Reflection through the origin does not change a score. -/
private theorem reflected_le {k t y : ℝ} (hk : 0 < k) :
    distance k (-t) (-y) ≤ distance k t y := by
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply le_trans (nearest hk (-(winding k t y)))
  have he : gap k (-t) (-y) (-winding k t y) = -residual k t y := by
    rw [residual_eq_gap]
    unfold gap
    rw [Int.cast_neg]
    ring
  rw [he, abs_neg]

theorem reflected {k t y : ℝ} (hk : 0 < k) :
    distance k (-t) (-y) = distance k t y := by
  apply le_antisymm (reflected_le hk)
  simpa only [neg_neg] using (reflected_le (t := -t) (y := -y) hk)

/-- Translation estimate using the sum of two chosen windings as a candidate. -/
theorem distance_sub_le {k t y u z : ℝ} (hk : 0 < k) :
    distance k t y - distance k u z ≤ distance k (t-u) (y-z) := by
  apply sub_le_iff_le_add'.mpr
  unfold distance
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply le_trans (nearest hk (winding k u z + winding k (t-u) (y-z)))
  have he : gap k t y (winding k u z + winding k (t-u) (y-z)) =
      residual k u z + residual k (t-u) (y-z) := by
    rw [residual_eq_gap, residual_eq_gap]
    unfold gap
    rw [Int.cast_add]
    ring
  rw [he]
  exact abs_add_le _ _

/-- Even across branch jumps the score changes by at most the wrapped
normal component of the perturbation. -/
theorem distance_change {k t y u z : ℝ} (hk : 0 < k) :
    |distance k t y - distance k u z| ≤ distance k (t-u) (y-z) := by
  apply abs_sub_le_iff.mpr
  refine ⟨distance_sub_le hk, ?_⟩
  rw [← reflected hk (t := t-u) (y := y-z), neg_sub, neg_sub]
  exact distance_sub_le hk

/-- Invariance under translation by any point of this arm. -/
theorem distance_translate {k t y s w : ℝ} (hk : 0 < k) (hw : distance k s w = 0) :
    distance k (t+s) (y+w) = distance k t y := by
  have h := distance_change (t := t+s) (u := t) (y := y+w) (z := y) hk
  rw [add_sub_cancel_left, add_sub_cancel_left, hw] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

end ElasticSpiral.Distance
end

namespace ElasticSpiral.Crossing

/-- Membership in the spiral of slope `k` after allowing every integer winding. -/
def onArm (k t y : ℝ) : Prop := ∃ m : ℤ, y = k * (t + 2 * Real.pi * m)

/-- Common crossings of the four slopes in the experiment. -/
def allFour (t y : ℝ) : Prop :=
  onArm (1/2) t y ∧ onArm (3/4) t y ∧ onArm 1 t y ∧ onArm (5/4) t y

/-- Reference lattice with steps 2π in angle and 30π in log-radius. -/
def lattice (t y : ℝ) : Prop :=
  ∃ z w : ℤ, t = 2 * Real.pi * z ∧ y = 2 * Real.pi * 15 * w

/-- The last three windings already determine integer coordinates of the crossing. -/
theorem three_force_lattice {t y : ℝ} (h₁ : onArm (3/4) t y)
    (h₂ : onArm 1 t y) (h₃ : onArm (5/4) t y) : lattice t y := by
  obtain ⟨b, hb⟩ := h₁
  obtain ⟨c, hc⟩ := h₂
  obtain ⟨d, hd⟩ := h₃
  refine ⟨3*b - 4*c, 3*c - b - 2*d, ?_, ?_⟩
  · push_cast
    linear_combination 4 * hb - 4 * hc
  · push_cast
    linear_combination -20 * hb + 45 * hc - 24 * hd

/-- Every lattice point works, with four explicit winding numbers. -/
theorem lattice_forces_four {t y : ℝ} (h : lattice t y) : allFour t y := by
  obtain ⟨z, w, rfl, rfl⟩ := h
  refine ⟨⟨30*w-z, ?_⟩, ⟨20*w-z, ?_⟩, ⟨15*w-z, ?_⟩, ⟨12*w-z, ?_⟩⟩ <;>
    push_cast <;> ring

end ElasticSpiral.Crossing

noncomputable section
namespace ElasticSpiral.Second
open ElasticSpiral.Distance ElasticSpiral.Crossing Real

/-- Second smallest of four arguments, counting ties with multiplicity. -/
def second (a b c d : ℝ) : ℝ :=
  min (max a b) (min (max a c) (min (max a d)
    (min (max b c) (min (max b d) (max c d)))))

/-- A threshold is attained by at least two arms exactly when some pair qualifies. -/
theorem second_le (a b c d r : ℝ) : second a b c d ≤ r ↔
    (a ≤ r ∧ b ≤ r) ∨ (a ≤ r ∧ c ≤ r) ∨ (a ≤ r ∧ d ≤ r) ∨
    (b ≤ r ∧ c ≤ r) ∨ (b ≤ r ∧ d ≤ r) ∨ (c ≤ r ∧ d ≤ r) := by
  simp only [second, min_le_iff, max_le_iff]

/-- The second smallest of the four arm distances, counting ties. -/
def score (t y : ℝ) : ℝ :=
  second (distance (1/2) t y) (distance (3/4) t y) (distance 1 t y) (distance (5/4) t y)

/-- The order statistic is nonnegative. -/
theorem score_nonneg (t y : ℝ) : 0 ≤ score t y := by
  unfold score second
  repeat' first | apply le_min | apply le_max_of_le_left | exact distance_nonneg _ _ _

end ElasticSpiral.Second
end

/-!
# Sharp global cutoff for three-probe alignment

A near-hit on a slope k constrains y/k - t modulo one turn.
Using both auxiliary probes assigns all four windings. Two independent
integer relations then force the assignment right up to a sharp threshold.
-/

namespace ElasticSpiral.Robust
open ElasticSpiral.Distance ElasticSpiral.Second ElasticSpiral.Crossing Real
noncomputable section

/-- After translation by (t, y), at least two arms lie within e at each of three sites. -/
def accepted (t y e : ℝ) : Prop :=
  score t y ≤ e ∧ score (t + π) (y + 15*π/4) ≤ e ∧ score t (y + 2*π) ≤ e

/-- A displacement inside one strip of perpendicular half-width e. -/
def strip (k x z e : ℝ) : Prop := |z-k*x| ≤ e*√(1+k^2)

/-- All four strips about the origin. -/
def polygon (x z e : ℝ) : Prop :=
  strip (1/2) x z e ∧ strip (3/4) x z e ∧ strip 1 x z e ∧ strip (5/4) x z e

private theorem near_of_strip {t y u v k e : ℝ} (hk : 0 < k) (a : onArm k u v)
    (b : strip k (t-u) (y-v) e) : distance k t y ≤ e := by
  obtain ⟨m,hm⟩ := a
  apply (div_le_iff₀ (show 0 < √(1+k^2) by positivity)).mpr
  apply (nearest hk m).trans
  have eq : gap k t y m = y-v-k*(t-u) := by
    unfold gap
    linear_combination hm
  rw [eq]
  exact b

/-- Any displacement in the polygon works, even without the smallness bound. -/
theorem sufficient {t y u v e : ℝ} (lat : lattice u v) (h : polygon (t-u) (y-v) e) :
    accepted t y e := by
  obtain ⟨a,b,c,d⟩ := lattice_forces_four lat
  obtain ⟨s₁,s₂,s₃,s₄⟩ := h
  have f := near_of_strip (by norm_num) a s₁
  have g := near_of_strip (by norm_num) b s₂
  have i := near_of_strip (by norm_num) c s₃
  have j := near_of_strip (by norm_num) d s₄
  have aux₁ : distance (3/4) π (15*π/4) = 0 :=
    (distance_eq_zero_iff (by norm_num)).mpr ⟨2,by push_cast; ring⟩
  have aux₂ : distance (5/4) π (15*π/4) = 0 :=
    (distance_eq_zero_iff (by norm_num)).mpr ⟨1,by push_cast; ring⟩
  have aux₃ : distance (1/2) 0 (2*π) = 0 :=
    (distance_eq_zero_iff (by norm_num)).mpr ⟨2,by push_cast; ring⟩
  have aux₄ : distance 1 0 (2*π) = 0 :=
    (distance_eq_zero_iff (by norm_num)).mpr ⟨1,by push_cast; ring⟩
  unfold accepted
  simp only [score,second_le]
  refine ⟨.inl ⟨f,g⟩, .inr (.inr (.inr (.inr (.inl ⟨?_,?_⟩)))), .inr (.inl ⟨?_,?_⟩)⟩
  · rwa [distance_translate (by norm_num) aux₁]
  · rwa [distance_translate (by norm_num) aux₂]
  · simpa only [add_zero] using (distance_translate (t:=t) (y:=y) (by norm_num) aux₃).le.trans f
  · simpa only [add_zero] using (distance_translate (t:=t) (y:=y) (by norm_num) aux₄).le.trans i

/-- The exact angular amplification factor. -/
def angleFactor : ℝ := 4/3 * (√(1+(1/2 : ℝ)^2) + √(1+(5/4 : ℝ)^2))

/-- The exact log-radius amplification factor. -/
def heightFactor : ℝ := 5/3 * √(1+(1/2 : ℝ)^2) + 2/3 * √(1+(5/4 : ℝ)^2)

/-- Two outer strips already imply these componentwise bounds. -/
theorem polygon_bounds {x z e : ℝ} (h : polygon x z e) :
    |x| ≤ angleFactor*e ∧ |z| ≤ heightFactor*e := by
  obtain ⟨a,_,_,b⟩ := h
  rw [strip,abs_le] at a b
  unfold angleFactor heightFactor
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith only [a,b]

private theorem root_bounds :
    0 ≤ √(1+(1/2 : ℝ)^2) ∧ √(1+(1/2 : ℝ)^2) ≤ 9/8 ∧
    0 ≤ √(1+(5/4 : ℝ)^2) ∧ √(1+(5/4 : ℝ)^2) ≤ 13/8 ∧
    9/8 ≤ √(1+(3/4 : ℝ)^2) ∧ 9/8 ≤ √(1+(1 : ℝ)^2) := by
  refine ⟨Real.sqrt_nonneg _,?_,Real.sqrt_nonneg _,?_,?_,?_⟩
  · rw [Real.sqrt_le_iff]; norm_num
  · rw [Real.sqrt_le_iff]; norm_num
  · exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num)
  · exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num)

/-- The upper-right vertex simultaneously attains both component bounds. -/
theorem vertex {e : ℝ} (he : 0 ≤ e) :
    polygon (angleFactor*e) (heightFactor*e) e := by
  have strip_of_unit : ∀ k : ℝ, |heightFactor-k*angleFactor| ≤ √(1+k^2) →
      strip k (angleFactor*e) (heightFactor*e) e := by
    intro k h
    unfold strip
    rw [← mul_assoc, ← sub_mul, abs_mul, abs_of_nonneg he, mul_comm e]
    exact mul_le_mul_of_nonneg_right h he
  obtain ⟨a,b,c,d,f,g⟩ := root_bounds
  refine ⟨strip_of_unit _ ?_,strip_of_unit _ ?_,strip_of_unit _ ?_,strip_of_unit _ ?_⟩ <;>
    unfold heightFactor angleFactor <;> apply abs_le.mpr <;> constructor <;>
    linarith only [a,b,c,d,f,g]

/-- First common tolerance at which an accepted translation can violate the angular bound. -/
def cutoff : ℝ := 2*π / (4*√5+15+√41)

private theorem roots :
    2 ≤ √5 ∧ √5 ≤ 5/2 ∧ 1 ≤ √2 ∧ √2 ≤ 3/2 ∧ 6 ≤ √41 ∧ √41 ≤ 7 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals first | rw [Real.sqrt_le_iff]; norm_num |
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num)

theorem cutoff_pos : 0 < cutoff := by unfold cutoff; positivity

theorem cutoff_eq : cutoff * (4*√5+15+√41) = 2*π := div_mul_cancel₀ _ (by positivity)

private theorem coarse {e : ℝ} (he : 0 ≤ e) (s : e < cutoff) : 14*e < π := by
  have a := (lt_div_iff₀ (by positivity : 0 < 4*√5+15+√41)).mp s
  obtain ⟨b,_,_,_,c,_⟩ := roots
  linarith only [a,he,mul_le_mul_of_nonneg_left b he,mul_le_mul_of_nonneg_left c he]

/-- Normalized phase error at winding index i on a grid of n steps per turn. -/
def band (t y e r c : ℝ) (n i : ℤ) : Prop :=
  |r*y-t-2*π*(i:ℝ)/(n:ℝ)| ≤ c*e

def sector (t y e r c : ℝ) (n j : ℤ) : Prop :=
  ∃ m : ℤ, band t y e r c n (n*m-j)

abbrev armA (t y e : ℝ) := sector t y e 2 (√5) 4
abbrev armB (t y e : ℝ) := sector t y e (4/3) (5/3) 3
abbrev armC (t y e : ℝ) := sector t y e 1 (√2) 8
abbrev armD (t y e : ℝ) := sector t y e (4/5) (√41/5) 5

private theorem normalize {t y e k u v r c : ℝ} {n j : ℤ}
    (hk : 0 < k) (hr : k*r = 1) (hc : k*c = √(1+k^2))
    (hn : (n:ℝ) ≠ 0) (hj : r*v-u = 2*π*j/n)
    (h : distance k (t+u) (y+v) ≤ e) : sector t y e r c n j := by
  let m := winding k (t+u) (y+v)
  refine ⟨m, ?_⟩
  have q := (div_le_iff₀ (by positivity : 0 < √(1+k^2))).mp h
  have eq : k*(r*y-t-2*π*((n*m-j:ℤ):ℝ)/n) = residual k (t+u) (y+v) := by
    rw [residual_eq_gap]
    change _ = gap k (t+u) (y+v) m
    unfold gap
    push_cast
    rw [show 2*π*((n:ℝ)*m-j)/n = 2*π*m-2*π*j/n by field_simp, ← hj]
    linear_combination (y+v)*hr
  apply le_of_mul_le_mul_left _ hk
  rw [← abs_of_pos hk, ← abs_mul, eq, abs_of_pos hk, ← mul_assoc, hc, mul_comm _ e]
  exact q

private theorem denoms :
    (1/2)*√5 = √(1+(1/2 : ℝ)^2) ∧
    (3/4)*(5/3) = √(1+(3/4 : ℝ)^2) ∧
    (1:ℝ)*√2 = √(1+(1:ℝ)^2) ∧
    (5/4)*(√41/5) = √(1+(5/4 : ℝ)^2) := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply (sq_eq_sq₀ (by positivity) (by positivity)).mp <;>
    rw [Real.sq_sqrt (by positivity)] <;> simp only [mul_pow,div_pow] <;>
    repeat' rw [Real.sq_sqrt (by positivity)]
  all_goals norm_num

def pairOf (a b c d : Prop) : Prop :=
  (a ∧ b) ∨ (a ∧ c) ∨ (a ∧ d) ∨ (b ∧ c) ∨ (b ∧ d) ∨ (c ∧ d)

private theorem sample {t y e u v : ℝ} {a b c d : ℤ}
    (ha : 2*v-u = 2*π*a/4) (hb : 4/3*v-u = 2*π*b/3)
    (hc : 1*v-u = 2*π*c/8) (hd : 4/5*v-u = 2*π*d/5)
    (h : score (t+u) (y+v) ≤ e) :
    pairOf (armA t y e a) (armB t y e b) (armC t y e c) (armD t y e d) := by
  obtain ⟨s₁,s₂,s₃,s₄⟩ := denoms
  have a' : distance (1/2) (t+u) (y+v) ≤ e → armA t y e a :=
    normalize (by norm_num) (by norm_num) s₁ (by norm_num) (by push_cast; exact ha)
  have b' : distance (3/4) (t+u) (y+v) ≤ e → armB t y e b :=
    normalize (by norm_num) (by norm_num) s₂ (by norm_num) (by push_cast; exact hb)
  have c' : distance 1 (t+u) (y+v) ≤ e → armC t y e c :=
    normalize (by norm_num) (by norm_num) s₃ (by norm_num) (by push_cast; exact hc)
  have d' : distance (5/4) (t+u) (y+v) ≤ e → armD t y e d :=
    normalize (by norm_num) (by norm_num) s₄ (by norm_num) (by push_cast; exact hd)
  rw [score,second_le] at h
  exact Or.imp (And.imp a' b') (Or.imp (And.imp a' c') (Or.imp (And.imp a' d')
    (Or.imp (And.imp b' c') (Or.imp (And.imp b' d') (And.imp c' d'))))) h

private theorem distinct {t y e r c : ℝ} {n j l : ℤ}
    (he : 0 ≤ e) (s : e < cutoff) (hc : c ≤ 5/2)
    (hn : 1 ≤ n) (sep : ∀ i : ℤ, n ≤ 5*|n*i-j+l|)
    (x : sector t y e r c n j) (w : sector t y e r c n l) : False := by
  obtain ⟨a,ha⟩ := x
  obtain ⟨b,hb⟩ := w
  have h : (n:ℝ) ≤ 5*|(n:ℝ)*((a:ℝ)-b)-j+l| := by exact_mod_cast (sep (a-b))
  have npos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have p : 2*π/5 ≤ |2*π*((n:ℝ)*((a:ℝ)-b)-j+l)/n| := by
    rw [abs_div,abs_mul,abs_of_pos npos,abs_of_pos (by positivity : 0 < 2*π)]
    apply (le_div_iff₀ npos).mpr
    linarith only [mul_le_mul_of_nonneg_left h pi_pos.le]
  rw [band,abs_le] at ha hb
  push_cast at ha hb
  have eq : 2*π*((n:ℝ)*((a:ℝ)-b)-j+l)/n =
      2*π*((n:ℝ)*a-j)/n - 2*π*((n:ℝ)*b-l)/n := by ring
  rw [eq] at p
  apply (not_lt.mpr p)
  rw [abs_lt]
  constructor <;> linarith only [ha,hb,coarse he s,he,mul_le_mul_of_nonneg_right hc he]

private theorem integer_lock {i : ℤ} (h : |2*π*(i:ℝ)| < 2*π) : i = 0 := by
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π)] at h
  have w : |(i:ℝ)| < 1 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*π)
    rwa [mul_one]
  rw [abs_lt] at w
  have l : -1 < i := by exact_mod_cast w.1
  have u : i < 1 := by exact_mod_cast w.2
  omega

/-- The winding constraints for every possible assignment of the four arms. -/
theorem relations {t y e : ℝ} {a b c d : ℤ} (he : 0 ≤ e) (s : e < cutoff)
    (ha : band t y e 2 (√5) 4 a)
    (hb : band t y e (4/3) (5/3) 3 b)
    (hc : band t y e 1 (√2) 8 c)
    (hd : band t y e (4/5) (√41/5) 5 d) :
    a-3*b+d = 0 ∧ b-c+d = 0 := by
  have h := (lt_div_iff₀ (by positivity : 0 < 4*√5+15+√41)).mp s
  rw [band,abs_le] at ha hb hc hd
  push_cast at ha hb hc hd
  constructor
  · apply integer_lock
    push_cast
    rw [abs_lt]
    constructor <;> linarith only [ha,hb,hd,h]
  · have aux : 8*√2+5+√41 ≤ 4*√5+15+√41 := by
      linarith only [roots.1,roots.2.2.2.1]
    have g := (mul_le_mul_of_nonneg_left aux he).trans_lt h
    apply integer_lock
    push_cast
    rw [abs_lt]
    constructor <;> linarith only [hb,hc,hd,g]

private theorem incompatible {t y e : ℝ} {a b c d : ℤ} (he : 0 ≤ e) (s : e < cutoff)
    (h : ¬ 4 ∣ a+c) (p : armA t y e a) (q : armB t y e b) (r : armC t y e c)
    (w : armD t y e d) : False := by
  obtain ⟨i,hi⟩ := p
  obtain ⟨j,hj⟩ := q
  obtain ⟨k,hk⟩ := r
  obtain ⟨m,hm⟩ := w
  obtain ⟨u,v⟩ := relations he s hi hj hk hm
  omega

private theorem complementary {a b c d a' b' c' d' : Prop} (p : pairOf a b c d)
    (q : pairOf a' b' c' d') (na : a → a' → False) (nb : b → b' → False)
    (nc : c → c' → False) (nd : d → d' → False) :
    (a ∧ b ∧ c' ∧ d') ∨ (a ∧ b' ∧ c ∧ d') ∨ (a ∧ b' ∧ c' ∧ d) ∨
    (a' ∧ b ∧ c ∧ d') ∨ (a' ∧ b ∧ c' ∧ d) ∨ (a' ∧ b' ∧ c ∧ d) := by
  rcases p with ⟨a,b⟩|⟨a,c⟩|⟨a,d⟩|⟨b,c⟩|⟨b,d⟩|⟨c,d⟩ <;>
    rcases q with ⟨a',b'⟩|⟨a',c'⟩|⟨a',d'⟩|⟨b',c'⟩|⟨b',d'⟩|⟨c',d'⟩
  · exact (na a a').elim
  · exact (na a a').elim
  · exact (na a a').elim
  · exact (nb b b').elim
  · exact (nb b b').elim
  · exact .inl ⟨a,b,c',d'⟩
  · exact (na a a').elim
  · exact (na a a').elim
  · exact (na a a').elim
  · exact (nc c c').elim
  · exact .inr (.inl ⟨a,b',c,d'⟩)
  · exact (nc c c').elim
  · exact (na a a').elim
  · exact (na a a').elim
  · exact (na a a').elim
  · exact .inr (.inr (.inl ⟨a,b',c',d⟩))
  · exact (nd d d').elim
  · exact (nd d d').elim
  · exact (nb b b').elim
  · exact (nc c c').elim
  · exact .inr (.inr (.inr (.inl ⟨a',b,c,d'⟩)))
  · exact (nb b b').elim
  · exact (nb b b').elim
  · exact (nc c c').elim
  · exact (nb b b').elim
  · exact .inr (.inr (.inr (.inr (.inl ⟨a',b,c',d⟩))))
  · exact (nd d d').elim
  · exact (nb b b').elim
  · exact (nb b b').elim
  · exact (nd d d').elim
  · exact .inr (.inr (.inr (.inr (.inr (⟨a',b',c,d⟩)))))
  · exact (nc c c').elim
  · exact (nd d d').elim
  · exact (nc c c').elim
  · exact (nd d d').elim
  · exact (nc c c').elim

private theorem assignment {t y e : ℝ} (h : accepted t y e) (s : e < cutoff) :
    armA t y e 8 ∧ armB t y e 6 ∧ armC t y e 8 ∧ armD t y e 5 := by
  have he := (score_nonneg t y).trans h.1
  have p := sample (a:=13) (b:=6) (c:=11) (d:=5)
    (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) h.2.1
  have q := sample (a:=8) (b:=4) (c:=8) (d:=4) (u:=0) (t:=t) (y:=y) (v:=2*π) (e:=e)
    (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    (by rw [add_zero]; exact h.2.2)
  have r := sample (a:=0) (b:=0) (c:=0) (d:=0) (u:=0) (t:=t) (y:=y) (v:=0) (e:=e)
    (by simp) (by simp) (by simp) (by simp) (by simpa only [add_zero] using h.1)
  have ca := roots.2.1
  have cb : (5:ℝ)/3 ≤ 5/2 := by norm_num
  have cc : √2 ≤ 5/2 := by linarith only [roots.2.2.2.1]
  have cd : √41/5 ≤ 5/2 := by linarith only [roots.2.2.2.2.2]
  have h' := complementary p q
    (distinct he s ca (by norm_num) (by intro i; rw [abs_eq_max_neg]; omega))
    (distinct he s cb (by norm_num) (by intro i; rw [abs_eq_max_neg]; omega))
    (distinct he s cc (by norm_num) (by intro i; rw [abs_eq_max_neg]; omega))
    (distinct he s cd (by norm_num) (by intro i; rw [abs_eq_max_neg]; omega))
  rcases h' with ⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|h'|⟨a,b,c,d⟩
  · exact (incompatible he s (by decide) a b c d).elim
  · have na : ¬ armA t y e 0 :=
      distinct he s ca (by norm_num) (by intro i; rw [abs_eq_max_neg]; omega) a
    have nb : ¬ armB t y e 0 :=
      distinct he s cb (by norm_num) (by intro i; rw [abs_eq_max_neg]; omega) b
    have nc : ¬ armC t y e 0 :=
      distinct he s cc (by norm_num) (by intro i; rw [abs_eq_max_neg]; omega) c
    have nd : ¬ armD t y e 0 :=
      distinct he s cd (by norm_num) (by intro i; rw [abs_eq_max_neg]; omega) d
    simp only [pairOf,na,nb,nc,nd,false_and,false_or] at r
  · exact (incompatible he s (by decide) a b c d).elim
  · exact (incompatible he s (by decide) a b c d).elim
  · exact h'
  · exact (incompatible he s (by decide) a b c d).elim

/-- Below the cutoff, the accepted translations form exactly the lattice translates of one polygon. -/
theorem sharp_geometry {t y e : ℝ} (s : e < cutoff) :
    accepted t y e ↔ ∃ u v, lattice u v ∧ polygon (t-u) (y-v) e := by
  refine ⟨fun h => ?_,fun ⟨_,_,l,p⟩ => sufficient l p⟩
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩,⟨m,hm⟩⟩ := assignment h s
  obtain ⟨r₁,r₂⟩ := relations ((score_nonneg t y).trans h.1) s hi hj hk hm
  have eq₁ : (4:ℝ)*(i-2)-9*(j-2)+5*(m-1) = 0 :=
    by exact_mod_cast (show 4*(i-2)-9*(j-2)+5*(m-1) = 0 by omega)
  have eq₂ : (3:ℝ)*(j-2)-8*(k-1)+5*(m-1) = 0 :=
    by exact_mod_cast (show 3*(j-2)-8*(k-1)+5*(m-1) = 0 by omega)
  let u : ℝ := 2*π*((i-2 : ℝ)-2*(k-1))
  let v : ℝ := 2*π*((i-2 : ℝ)-(k-1))
  have b : v = 3/4*(u+2*π*(j-2)) := by
    unfold u v
    linear_combination π/8 * eq₁ - π/8 * eq₂
  have c : v = 1*(u+2*π*(k-1)) := by unfold u v; ring
  have d : v = 5/4*(u+2*π*(m-1)) := by
    unfold u v
    linear_combination -π/8 * eq₁ - 3*π/8 * eq₂
  have l : lattice u v := three_force_lattice
    ⟨j-2,by push_cast; exact b⟩ ⟨k-1,by push_cast; exact c⟩ ⟨m-1,by push_cast; exact d⟩
  obtain ⟨s₁,s₂,s₃,s₄⟩ := denoms
  rw [band,abs_le] at hi hj hk hm
  push_cast at hi hj hk hm
  refine ⟨u,v,l,?_,?_,?_,?_⟩
  · rw [strip,abs_le,← s₁]
    unfold u v
    constructor <;> linarith only [hi]
  · rw [strip,abs_le,← s₂]
    constructor <;> linarith only [hj,b]
  · rw [strip,abs_le,← s₃]
    constructor <;> linarith only [hk,c]
  · rw [strip,abs_le,← s₄]
    constructor <;> linarith only [hm,d]

/-- Sharp coordinate error bounds on the full open range. -/
theorem full_bounds {t y e : ℝ} (h : accepted t y e) (s : e < cutoff) :
    ∃ u v, lattice u v ∧ |t-u| ≤ angleFactor*e ∧ |y-v| ≤ heightFactor*e := by
  obtain ⟨u,v,l,p⟩ := (sharp_geometry s).mp h
  exact ⟨u,v,l,polygon_bounds p⟩

private theorem factor_bounds : angleFactor ≤ 4 ∧ heightFactor ≤ 4 := by
  obtain ⟨a,_,_,b⟩ := denoms
  unfold angleFactor heightFactor
  rw [← a, ← b]
  constructor <;> linarith only [roots.2.1,roots.2.2.2.2.2]

private theorem origin_min {x p : ℝ} (hx : 0 ≤ x) (hp : 2*x ≤ p) (n : ℤ) :
    x ≤ |x - p*n| := by
  rcases le_or_gt n 0 with h|h
  · have a : (n:ℝ) ≤ 0 := by exact_mod_cast h
    apply le_trans _ (le_abs_self _)
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p by linarith) a]
  · have a : (1:ℝ) ≤ n := by exact_mod_cast (show (1:ℤ) ≤ n from h)
    apply le_trans _ (neg_le_abs _)
    linarith [mul_le_mul_of_nonneg_left a (show 0 ≤ p by linarith)]

/-- One accepted translation attains both sharp bounds simultaneously. -/
theorem full_sharp {e : ℝ} (he : 0 ≤ e) (s : e < cutoff) :
    accepted (angleFactor*e) (heightFactor*e) e ∧
      ∀ u v, lattice u v → angleFactor*e ≤ |angleFactor*e-u| ∧
        heightFactor*e ≤ |heightFactor*e-v| := by
  constructor
  · exact sufficient (show lattice 0 0 from ⟨0,0,by simp,by simp⟩)
      (by simpa only [sub_zero] using vertex he)
  rintro u v ⟨m,n,rfl,rfl⟩
  constructor
  · apply origin_min (by unfold angleFactor; positivity)
    linarith only [coarse he s,he,mul_le_mul_of_nonneg_right factor_bounds.1 he]
  · apply origin_min (by unfold heightFactor; positivity)
    linarith only [coarse he s,he,mul_le_mul_of_nonneg_right factor_bounds.2 he]

private theorem via_winding {t y k e : ℝ} (hk : 0 < k) (m : ℤ)
    (h : |y-k*(t+2*π*m)| ≤ e*√(1+k^2)) : distance k t y ≤ e :=
  (div_le_iff₀ (by positivity : 0 < √(1+k^2))).mpr ((nearest hk m).trans h)

def falseAngle : ℝ := 17*π+(2*√5+5)*cutoff
def falseHeight : ℝ := 69*π/4+(3*√5+5)*cutoff/2

theorem boundary_hit : accepted falseAngle falseHeight cutoff := by
  have a := cutoff_eq
  have b := cutoff_pos
  have c := mul_le_mul_of_nonneg_right roots.2.2.2.2.1 b.le
  have d := mul_le_mul_of_nonneg_right roots.2.2.2.2.2 b.le
  have f := mul_le_mul_of_nonneg_right roots.2.2.1 b.le
  have g := mul_le_mul_of_nonneg_right roots.1 b.le
  obtain ⟨s₁,s₂,s₃,s₄⟩ := denoms
  have h₁ : distance (3/4) falseAngle falseHeight ≤ cutoff := by
    apply via_winding (by norm_num) 3
    rw [abs_le,← s₂]
    unfold falseAngle falseHeight
    push_cast
    constructor <;> linarith only [b]
  have h₂ : distance 1 falseAngle falseHeight ≤ cutoff := by
    apply via_winding (by norm_num) 0
    rw [abs_le,← s₃]
    unfold falseAngle falseHeight
    push_cast
    constructor <;> linarith only [a,b,c,d,f]
  have h₃ : distance (1/2) (falseAngle+π) (falseHeight+15*π/4) ≤ cutoff := by
    apply via_winding (by norm_num) 12
    rw [abs_le,← s₁]
    unfold falseAngle falseHeight
    push_cast
    constructor <;> linarith only [b,g]
  have h₄ : distance (5/4) falseAngle (falseHeight+2*π) ≤ cutoff := by
    apply via_winding (by norm_num) (-1)
    rw [abs_le,← s₄]
    unfold falseAngle falseHeight
    push_cast
    constructor <;> linarith only [a,b,c]
  have eq₁ : distance (3/4) π (15*π/4) = 0 :=
    (distance_eq_zero_iff (by norm_num)).mpr ⟨2,by push_cast; ring⟩
  have eq₂ : distance 1 0 (2*π) = 0 :=
    (distance_eq_zero_iff (by norm_num)).mpr ⟨1,by push_cast; ring⟩
  unfold accepted
  simp only [score,second_le]
  refine ⟨.inr (.inr (.inr (.inl ⟨h₁,h₂⟩))), .inl ⟨h₃,?_⟩,
    .inr (.inr (.inr (.inr (.inr ⟨?_,h₄⟩))))⟩
  · rwa [distance_translate (by norm_num) eq₁]
  · simpa only [add_zero] using
      (distance_translate (t:=falseAngle) (y:=falseHeight) (by norm_num) eq₂).le.trans h₂

theorem boundary_far {u v : ℝ} (h : lattice u v) : 5*cutoff < |falseAngle-u| := by
  obtain ⟨m,n,rfl,_⟩ := h
  have a := cutoff_eq
  have b := cutoff_pos
  have c := mul_le_mul_of_nonneg_right roots.2.2.2.2.1 b.le
  have d := mul_le_mul_of_nonneg_right roots.1 b.le
  unfold falseAngle
  by_cases hm : m ≤ 8
  · have e : (m:ℝ) ≤ 8 := by exact_mod_cast hm
    apply lt_of_lt_of_le _ (le_abs_self _)
    linarith only [mul_le_mul_of_nonneg_left e pi_pos.le,pi_pos,b,d]
  · have e : (9:ℝ) ≤ m := by exact_mod_cast (show 9 ≤ m by omega)
    apply lt_of_lt_of_le _ (neg_le_abs _)
    linarith only [mul_le_mul_of_nonneg_left e pi_pos.le,a,b,c]

/-- The open endpoint cannot be extended. At the cutoff a shift passes
all three tests yet exceeds the best subcritical angular bound. -/
theorem cutoff_failure :
    ∃ t y, accepted t y cutoff ∧
      ∀ u v, lattice u v → angleFactor*cutoff < |t-u| := by
  refine ⟨falseAngle,falseHeight,boundary_hit,fun u v h => ?_⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (factor_bounds.1.trans (by norm_num : (4:ℝ) ≤ 5)) cutoff_pos.le) (boundary_far h)

end
end ElasticSpiral.Robust
