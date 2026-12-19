/-
Golden-window conjecture, Theorem 3.2(3) — conditional Lean formalisation.

Author: Takuya Nemoto. Source paper (non-peer-reviewed preprint):
"Resolution of the Golden-Window Conjecture and Related Results on
β-Transformations with a Hole and on the Trinity-Infinity Series II Game",
Figshare DOI 10.6084/m9.figshare.35050300.

The statement is conditional: the Lu–Steiner–Zou dimension formula is an
explicit hypothesis (`LiteratureHypotheses`), not an axiom and not proved
here. No `sorry`, no custom axioms; only the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

import Mathlib

/-!
# Golden-window conjecture: formalisation, stages 1–7

Source: Takuya Nemoto, *Resolution of the Golden-Window Conjecture and
Related Results on β-Transformations with a Hole and on the
Trinity-Infinity Series II Game*, 18 November 2026,
Figshare DOI 10.6084/m9.figshare.35050300 (conjecture:
10.6084/m9.figshare.34419198).

Scope decision (author, 2026-12-15): formalisation targets only the
paper's *new* results.  This is the Palomar Registry port of that
development (namespace `GoldenWindowProof`): the one known theorem
used, the Lu--Steiner--Zou dimension formula, is an explicit
hypothesis (`LiteratureHypotheses`), not an axiom, so the proved
statement below is conditional and depends only on the three
standard Lean axioms.  The new result formalised at this stage is
Theorem 3.2(3); stage 2 proves every step of it that follows from
the dimension-formula hypothesis alone
(see "Stage 2" below), stage 4 proves the two end limits of `h`
and `dim`, stage 5 builds word counts and the topological
entropy of `Ωδ` with its monotonicity in `δ`, stage 6 identifies
that entropy with `h` by the first-return decomposition (hence
monotonicity of `h` and strict monotonicity of `dim`), and
stage 7 proves continuity of `h` (right continuity from word
counts, left continuity by block repetition at an exact stop),
completing Theorem 3.2(3) with no `sorry`.  Theorems A--D of §4
are formalised in the existing development and are not part of
this Palomar entry.

Credit split, exactly as in the paper (§3, p. 3):
* Theorem 3.1 (measure zero) and Theorem 3.2(1) (dimension formula)
  and 3.2(2) (dimension < 1) are special cases of Lu–Steiner–Zou
  [Theorem 1.2, Proposition 2.5]; the paper gives elementary proofs
  but credits the statements to them.  The equality `dimB = dimH` in
  3.2(1) is "not stated in the texts read"; Mathlib has no box
  dimension, so that part is recorded in a comment only.
* Theorem 3.2(3) (strict monotonicity, continuity and the end limits
  along the curve `t = t(β)`, where base and hole move together) was
  not found in the texts read and is the paper's new result here.
-/

open Set MeasureTheory Filter Topology

namespace GoldenWindowProof

open Classical

/-- Compatibility shim: `le_or_lt` was removed from Mathlib. -/
theorem le_or_lt (a b : ℝ) : a ≤ b ∨ b < a := le_total a b |>.elim Or.inl (fun h => (lt_or_eq_of_le h).elim Or.inr (fun h => Or.inl h.ge))

/-- Compatibility shim for the old `Summable.of_norm_bounded` signature. -/
theorem summable_of_norm_bounded {ι E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ι → E} (g : ι → ℝ) (hg : Summable g) (h : ∀ i, ‖f i‖ ≤ g i) : Summable f :=
  hg.of_norm_bounded h

/-- The golden ratio `φ`, as in the paper.  The window is
`1/φ < δ < 2/3`, equivalently `β = 1/δ ∈ (3/2, φ)`. -/
noncomputable abbrev φ : ℝ := Real.goldenRatio

/-- The greedy β-transformation `Tβ(y) = βy - ⌊βy⌋` (§2.2). -/
noncomputable def betaTransform (β y : ℝ) : ℝ := β * y - ⌊β * y⌋

/-- The right end of the hole: `t(β) = (2 - β)/(β - 1)` (§2.2).
The hole is `(t(β), 1)`. -/
noncomputable def holeEnd (β : ℝ) : ℝ := (2 - β) / (β - 1)

/-- The survivor set of the β-transformation with hole `(t(β), 1)`:
`K = {y ∈ [0,1) : Tβⁿ(y) ≤ t(β) for all n ≥ 0}` (§2.2). -/
def survivorK (β : ℝ) : Set ℝ :=
  {y ∈ Set.Ico 0 1 | ∀ n : ℕ, (betaTransform β)^[n] y ≤ holeEnd β}

/-- `X = (2δ - 1)/(δ(1 - δ)) = 1/(1-δ) - 1/δ` (§2.1). -/
noncomputable def X (δ : ℝ) : ℝ := (2 * δ - 1) / (δ * (1 - δ))

/-- The two branches' domains: `L = [0, δX]`, `R = [1, X]`, and the
hole `H = (δX, 1)` (§2.1). -/
def L (δ : ℝ) : Set ℝ := Set.Icc 0 (δ * X δ)
def R (δ : ℝ) : Set ℝ := Set.Icc 1 (X δ)
def H (δ : ℝ) : Set ℝ := Set.Ioo (δ * X δ) 1

/-- The piecewise map `T(x) = βx` on `L`, `T(x) = β(x - 1)` on `R`,
with `β = 1/δ` (§2.1).  Outside `L ∪ R` the value is irrelevant to
the survivor set; we use the `L` branch there. -/
noncomputable def T (δ x : ℝ) : ℝ :=
  if x ∈ R δ then (x - 1) / δ else x / δ

/-- The survivor set `S = {x ∈ [0, X] : Tⁿx ∈ L ∪ R for all n ≥ 0}`
(§2.1).  The paper's payoff set `Tδ` lies in two affine images of
`S` and contains one of them, hence has the same Lebesgue-null
status and Hausdorff/box dimensions; `Tδ` itself (a game-theoretic
definition) is not formalised at this stage. -/
def survivorS (δ : ℝ) : Set ℝ :=
  {x ∈ Set.Icc 0 (X δ) | ∀ n : ℕ, (T δ)^[n] x ∈ L δ ∪ R δ}

/-- The forced path (§2.3): `s₀ = X`, and
`sₖ₊₁ = β(sₖ - 1)` if `sₖ ≥ 1` (digit `dₖ = 1`),
`sₖ₊₁ = β sₖ` if `sₖ < δX` (digit `dₖ = 0`),
stopping when `sₖ ∈ [δX, 1)`.  Here the recursion is continued
formally past the stopping point by the same two branches; the
return set below only reads the path up to the stop, matching the
paper (see the note in the README). -/
noncomputable def forcedPath (δ : ℝ) : ℕ → ℝ
  | 0 => X δ
  | (k + 1) =>
      if 1 ≤ forcedPath δ k then (forcedPath δ k - 1) / δ
      else forcedPath δ k / δ

/-- The first-return set `Aδ = {k + 1 : sₖ ≥ δX}` (§2.3), read
along the forced path until it stops. -/
def returnSet (δ : ℝ) : Set ℕ :=
  {n | ∃ k, n = k + 1 ∧ δ * X δ ≤ forcedPath δ k ∧
        ∀ j < k, forcedPath δ j ∉ Set.Ico (δ * X δ) 1}

/-- The generating function `Gδ(z) = ∑_{n ∈ Aδ} zⁿ` (§2.3). -/
noncomputable def G (δ z : ℝ) : ℝ := ∑' n : returnSet δ, z ^ (n : ℕ)

/-- `z*(δ)`, the root of `Gδ = 1` in `(0, 1)` (§2.3).  Existence and
uniqueness are part of Theorem 3.2's proof; at this stage the root
is chosen by classical choice and its defining property is proved
below from the dimension-formula hypothesis (`zStar_spec`). -/
noncomputable def zStar (δ : ℝ) : ℝ :=
  if h : ∃ z ∈ Set.Ioo 0 1, G δ z = 1 then Classical.choose h else 0

/-- The entropy `h(δ) = -log z*(δ)` (§2.3). -/
noncomputable def h (δ : ℝ) : ℝ := -Real.log (zStar δ)

/-- The Hausdorff dimension of `S`, as a real number.  In the window
Theorem 3.2 gives `dimH S < 1`, so `ENNReal.toReal` loses nothing
there; outside the window this is only a convention. -/
noncomputable def dim (δ : ℝ) : ℝ := (dimH (survivorS δ)).toReal

/-- The golden window `1/φ < δ < 2/3`. -/
def window : Set ℝ := Set.Ioo (1 / φ) (2 / 3)

/-! ## Elementary facts that are proved now -/

@[simp] public theorem betaTransform_zero (β : ℝ) : betaTransform β 0 = 0 := by
  simp [betaTransform]

/-- At the right end `β = 3/2` (i.e. `δ = 2/3`) the hole closes:
`t(3/2) = 1`. -/
theorem holeEnd_three_halves : holeEnd (3 / 2) = 1 := by
  norm_num [holeEnd]

/-- `0` always survives, provided the hole end is non-negative
(in the window `t(β) ∈ (0, 1)`). -/
theorem iterate_betaTransform_zero (β : ℝ) (n : ℕ) :
    (betaTransform β)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ m ihm => rw [Function.iterate_succ_apply', ihm, betaTransform_zero]

theorem zero_mem_survivorK {β : ℝ} (hβ : 0 ≤ holeEnd β) :
    0 ∈ survivorK β := by
  refine ⟨⟨le_refl 0, one_pos⟩, fun n => ?_⟩
  rw [iterate_betaTransform_zero]
  exact hβ

/-! ## Literature hypothesis (Palomar conditional restatement)

The Lu--Steiner--Zou dimension formula (Theorem 3.2(1)(2) of the
paper, special cases of their results) is the single literature
input.  For the Palomar Registry it is stated as an explicit
hypothesis, not an axiom: a proved Solution declaration may depend
only on `propext`, `Classical.choice` and `Quot.sound`.

The other three axioms of the existing formalisation are gone:
the reduction `S = δ⁻¹K` and measure-zero were used by no theorem
here, and `zStar_spec` is proved below from the dimension formula
alone (the root is `z = δ ^ dim δ`, following the Defense file of
the existing development).

`variable [LiteratureHypotheses]` is in scope for the rest of the
file, so every theorem below that needs the hypothesis carries it
as an instance argument; Lean also attaches it to theorems that do
not need it, which is why the unused-section-variable linter is
disabled.  The advertised statement is exact either way. -/

/-- The single literature hypothesis: Theorem 3.2(1) (dimension
formula) and 3.2(2) (bound), known results that are special cases
of Lu--Steiner--Zou [Theorem 1.2, Proposition 2.5].  The paper
also states `dimB S = dimH S` ("not stated in the texts read");
Mathlib has no box dimension, so that equality is not formalised
here.  The uniqueness of `s` is the paper's "the unique `s ∈ (0,1)`
with `∑_{n ∈ Aδ} δ^{ns} = 1`". -/
class LiteratureHypotheses : Prop where
  dimension_formula :
    ∀ {δ : ℝ}, δ ∈ window →
      dim δ = h δ / Real.log (1 / δ)
        ∧ dim δ < 1
        ∧ dim δ ∈ Set.Ioo 0 1
        ∧ (∑' n : returnSet δ, δ ^ ((n : ℕ) * dim δ)) = 1
        ∧ ∀ s ∈ Set.Ioo 0 1,
            (∑' n : returnSet δ, δ ^ ((n : ℕ) * s)) = 1 → s = dim δ

variable [LiteratureHypotheses]

set_option linter.unusedSectionVars false

/-- The dimension formula, from the literature hypothesis.  This
keeps the name and type of the former axiom; it is now a theorem
conditional on `LiteratureHypotheses`. -/
theorem known_lu_steiner_zou_dimension_formula {δ : ℝ}
    (hδ : δ ∈ window) :
    dim δ = h δ / Real.log (1 / δ)
      ∧ dim δ < 1
      ∧ dim δ ∈ Set.Ioo 0 1
      ∧ (∑' n : returnSet δ, δ ^ ((n : ℕ) * dim δ)) = 1
      ∧ ∀ s ∈ Set.Ioo 0 1,
          (∑' n : returnSet δ, δ ^ ((n : ℕ) * s)) = 1 → s = dim δ :=
  LiteratureHypotheses.dimension_formula hδ

/-- The defining property of `z*(δ)` (§2.3): in the window, `Gδ`
has a root in `(0, 1)` and `zStar δ` is one.  Formerly an axiom;
proved here from the dimension-formula hypothesis alone, since
`z = δ ^ dim δ` is such a root (Defense file of the existing
development). -/
theorem zStar_spec {δ : ℝ} (hδ : δ ∈ window) :
    zStar δ ∈ Set.Ioo 0 1 ∧ G δ (zStar δ) = 1 := by
  obtain ⟨-, -, hdim, hsum, -⟩ :=
    LiteratureHypotheses.dimension_formula hδ
  obtain ⟨hlo, hhi⟩ := hδ
  have hφ : (0 : ℝ) < φ := Real.goldenRatio_pos
  have hδ0 : 0 < δ := lt_trans (one_div_pos.mpr hφ) hlo
  have hδ1 : δ < 1 := lt_trans hhi (by norm_num)
  have hex : ∃ z ∈ Set.Ioo 0 1, G δ z = 1 := by
    refine ⟨δ ^ dim δ, ⟨Real.rpow_pos_of_pos hδ0 _,
      Real.rpow_lt_one hδ0.le hδ1 hdim.1⟩, ?_⟩
    unfold G
    rw [← hsum]
    congr 1
    ext n
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0.le, mul_comm]
  simp only [zStar, dif_pos hex]
  exact Classical.choose_spec hex

/-! ## Stage 2: reductions for Theorem 3.2(3)

The paper's proof of 3.2(3) (§3, "Strictly increasing / Continuous /
Limits") runs through the entropy `h`: monotonicity of `h` comes from
the coding-set inclusion `Ωδ ⊆ Ωδ'` plus the identification of `h`
with the topological entropy of `Ωδ`; continuity of `h` comes from
word counts of the subshifts `Ωδ`; the end limits come from return-gap
and hole-measure estimates.  None of that entropy machinery exists in
Mathlib, and it is *new-result* content, so it may not be added as an
assumption.  What is proved here, from the dimension-formula
hypothesis alone,
is every step of 3.2(3) that does not need that machinery:

* `h δ > 0` in the window;
* `MonotoneOn h window → StrictMonoOn dim window`
  (the paper's inequality `dim δ ≤ h δ' / log(1/δ) < dim δ'`);
* `ContinuousOn h window → ContinuousOn dim window`;
* the two end limits of `dim` from the corresponding limits of `h`;
* the coding-set inclusion `Ωδ ⊆ Ωδ'` itself (the first step of the
  paper's monotonicity argument; the missing link is
  `h = entropy of Ωδ`, see README). -/

theorem phi_pos : 0 < φ := by
  have h5 : (0:ℝ) < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  simp only [φ, Real.goldenRatio]
  linarith

theorem inv_phi_pos : 0 < 1 / φ := by positivity

/-- `1/φ < 2/3`, so the window is non-empty and its left end lies
strictly below its right end. -/
theorem inv_phi_lt_two_thirds : 1 / φ < 2 / 3 := by
  have h5 : (2:ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hφ : (3:ℝ) / 2 < φ := by
    simp only [φ, Real.goldenRatio]; linarith
  rw [div_lt_div_iff₀ phi_pos (by norm_num : (0:ℝ) < 3)]
  linarith

theorem window_bounds {δ : ℝ} (hδ : δ ∈ window) :
    0 < δ ∧ δ < 1 ∧ 0 < Real.log (1 / δ) := by
  obtain ⟨hlo, hhi⟩ := hδ
  have hδ0 : 0 < δ := lt_trans inv_phi_pos hlo
  have hδ1 : δ < 1 := lt_trans hhi (by norm_num)
  refine ⟨hδ0, hδ1, Real.log_pos ?_⟩
  rw [lt_div_iff₀ hδ0]; simpa using hδ1

/-- In the window the entropy is positive: `dim δ ∈ (0,1)` and
`dim δ = h δ / log(1/δ)` with `log(1/δ) > 0` (dimension-formula
hypothesis, Theorem 3.2(1)(2)).  The paper cites `h > 0` from [1]. -/
theorem h_pos_of_mem_window {δ : ℝ} (hδ : δ ∈ window) : 0 < h δ := by
  obtain ⟨hformula, _, hdim, -, -⟩ :=
    known_lu_steiner_zou_dimension_formula hδ
  obtain ⟨-, -, hlog⟩ := window_bounds hδ
  have : 0 < h δ / Real.log (1 / δ) := by
    rw [← hformula]; exact hdim.1
  exact (div_pos_iff_of_pos_right hlog).1 this

/-- Strict monotonicity of `dim` from (non-strict) monotonicity of
`h`: the paper's argument.  For `δ < δ'` in the window,
`dim δ = h δ / log(1/δ) ≤ h δ' / log(1/δ) < h δ' / log(1/δ') = dim δ'`,
using `h δ ≤ h δ'`, `h δ' > 0`, and `log(1/δ)` strictly decreasing.
The remaining input, `MonotoneOn h window`, is the entropy step. -/
theorem strictMonoOn_dim_of_monotoneOn_h
    (hh : MonotoneOn h window) : StrictMonoOn dim window := by
  intro δ hδ δ' hδ' hlt
  obtain ⟨hδ0, hδ1, hlog⟩ := window_bounds hδ
  obtain ⟨hδ'0, hδ'1, hlog'⟩ := window_bounds hδ'
  have hformula := (known_lu_steiner_zou_dimension_formula hδ).1
  have hformula' := (known_lu_steiner_zou_dimension_formula hδ').1
  have hle : h δ ≤ h δ' := hh hδ hδ' hlt.le
  have hh' : 0 < h δ' := h_pos_of_mem_window hδ'
  have hloglt : Real.log (1 / δ') < Real.log (1 / δ) := by
    apply Real.log_lt_log (by positivity)
    exact one_div_lt_one_div_of_lt hδ0 hlt
  rw [hformula, hformula']
  calc h δ / Real.log (1 / δ)
      ≤ h δ' / Real.log (1 / δ) :=
        div_le_div_of_nonneg_right hle hlog.le
    _ < h δ' / Real.log (1 / δ') :=
        div_lt_div_of_pos_left hh' hlog' hloglt

/-- Continuity of `dim` on the window from continuity of `h` there:
`dim = h / log(1/δ)` and the denominator is continuous and positive
on the window.  The remaining input, `ContinuousOn h window`, is the
entropy step (word counts of decreasing subshifts, §3). -/
theorem continuousOn_dim_of_continuousOn_h
    (hh : ContinuousOn h window) : ContinuousOn dim window := by
  have hden : ContinuousOn (fun δ => Real.log (1 / δ)) window := by
    apply ContinuousOn.log
    · exact continuousOn_const.div continuousOn_id
        (fun δ hδ => (window_bounds hδ).1.ne')
    · intro δ hδ
      exact one_div_ne_zero (window_bounds hδ).1.ne'
  have hdiv : ContinuousOn (fun δ => h δ / Real.log (1 / δ)) window :=
    hh.div hden (fun δ hδ => (window_bounds hδ).2.2.ne')
  refine hdiv.congr (fun δ hδ => ?_)
  exact (known_lu_steiner_zou_dimension_formula hδ).1

/-- Left end limit of `dim` from that of `h`: if `h δ → 0` as
`δ ↓ 1/φ`, then `dim δ = h δ / log(1/δ) → 0 / log φ = 0`.
The remaining input is the return-gap estimate of §3 ("Limits"). -/
theorem tendsto_dim_left_of_tendsto_h
    (hh : Tendsto h (𝓝[>] (1 / φ)) (𝓝 0)) :
    Tendsto dim (𝓝[>] (1 / φ)) (𝓝 0) := by
  have hev : dim =ᶠ[𝓝[>] (1 / φ)] fun δ => h δ / Real.log (1 / δ) := by
    have hmem : ∀ᶠ δ in 𝓝[>] (1 / φ), δ ∈ window := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Iio_mem_nhds inv_phi_lt_two_thirds] with δ hδ hgt
      exact ⟨hgt, hδ⟩
    filter_upwards [hmem] with δ hδ
    exact (known_lu_steiner_zou_dimension_formula hδ).1
  refine Tendsto.congr' hev.symm ?_
  have hden : Tendsto (fun δ => Real.log (1 / δ)) (𝓝[>] (1 / φ))
      (𝓝 (Real.log φ)) := by
    have hcont : ContinuousAt (fun δ => Real.log (1 / δ)) (1 / φ) := by
      apply ContinuousAt.log
      · exact continuousAt_const.div continuousAt_id inv_phi_pos.ne'
      · positivity
    have hlim : Tendsto (fun δ => Real.log (1 / δ)) (𝓝[>] (1 / φ))
        (𝓝 (Real.log (1 / (1 / φ)))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    rwa [one_div_one_div] at hlim
  have := hh.div hden (Real.log_pos (by
    have h5 : (1:ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    simp only [φ, Real.goldenRatio]; linarith)).ne'
  simpa only [Pi.div_def, Pi.sub_def, Pi.neg_def, sub_self, neg_zero, zero_div] using this

/-- Right end limit of `dim` from that of `h`: if
`h δ → log(3/2)` as `δ ↑ 2/3`, then
`dim δ = h δ / log(1/δ) → log(3/2) / log(3/2) = 1`.
The remaining input is the hole-measure estimate `Gδ(δ) → 1` of §3. -/
theorem tendsto_dim_right_of_tendsto_h
    (hh : Tendsto h (𝓝[<] (2 / 3 : ℝ)) (𝓝 (Real.log (3 / 2)))) :
    Tendsto dim (𝓝[<] (2 / 3 : ℝ)) (𝓝 1) := by
  have hev : dim =ᶠ[𝓝[<] (2 / 3 : ℝ)] fun δ => h δ / Real.log (1 / δ) := by
    have hmem : ∀ᶠ δ in 𝓝[<] (2 / 3 : ℝ), δ ∈ window := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Ioi_mem_nhds inv_phi_lt_two_thirds] with δ hδ hlt
      exact ⟨hδ, hlt⟩
    filter_upwards [hmem] with δ hδ
    exact (known_lu_steiner_zou_dimension_formula hδ).1
  refine Tendsto.congr' hev.symm ?_
  have hden : Tendsto (fun δ => Real.log (1 / δ)) (𝓝[<] (2 / 3 : ℝ))
      (𝓝 (Real.log (3 / 2))) := by
    have hcont : ContinuousAt (fun δ => Real.log (1 / δ)) (2 / 3) := by
      apply ContinuousAt.log
      · exact continuousAt_const.div continuousAt_id (by norm_num)
      · norm_num
    have hlim : Tendsto (fun δ => Real.log (1 / δ)) (𝓝[<] (2 / 3 : ℝ))
        (𝓝 (Real.log (1 / (2 / 3 : ℝ)))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    norm_num at hlim ⊢
    exact hlim
  have hne : Real.log (3 / 2 : ℝ) ≠ 0 :=
    (Real.log_pos (by norm_num)).ne'
  have := hh.div hden hne
  rwa [div_self hne] at this

/-- The coding set of §3 ("Strictly increasing"): in the coding
`e = 1 - a` the itinerary set is
`Ωδ = {e ∈ {0,1}^ℕ : ∑ᵢ e_{k+i} δ^{i+1} ≥ 1 for all k}`. -/
def codingSet (δ : ℝ) : Set (ℕ → ℕ) :=
  {e | (∀ i, e i ≤ 1) ∧
    ∀ k, 1 ≤ ∑' i, (e (k + i) : ℝ) * δ ^ (i + 1)}

/-- The coding-set inclusion `Ωδ ⊆ Ωδ'` for `0 ≤ δ ≤ δ' < 1`:
each constraint's left side is non-decreasing in `δ` (§3).
This is the first step of the paper's monotonicity argument; the
second step — `h δ` is the topological entropy of `Ωδ`, hence
non-decreasing in `δ` — is not formalised (no subshift/entropy
machinery in Mathlib; see README). -/
theorem codingSet_mono {δ δ' : ℝ} (hδ : 0 ≤ δ) (hle : δ ≤ δ')
    (hδ' : δ' < 1) : codingSet δ ⊆ codingSet δ' := by
  intro e he
  obtain ⟨he01, hege⟩ := he
  refine ⟨he01, fun k => le_trans (hege k) ?_⟩
  have hδ'0 : 0 ≤ δ' := le_trans hδ hle
  have hsumm : ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun i => (e (k + i) : ℝ) * r ^ (i + 1)) := by
    intro r hr0 hr1
    apply summable_of_norm_bounded (fun i => r ^ (i + 1))
    · exact (summable_geometric_of_lt_one hr0 hr1).mul_left r |>.congr
        (fun i => by rw [pow_succ'])
    · intro i
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr0]
      have he1 : (e (k + i) : ℝ) ≤ 1 := by
        exact_mod_cast he01 (k + i)
      have hpow : (0:ℝ) ≤ r ^ (i + 1) := pow_nonneg hr0 _
      calc |(e (k + i) : ℝ)| * r ^ (i + 1)
          ≤ 1 * r ^ (i + 1) := by
            apply mul_le_mul_of_nonneg_right _ hpow
            rw [abs_of_nonneg (by positivity)]; exact he1
        _ = r ^ (i + 1) := one_mul _
  apply Summable.tsum_le_tsum _ (hsumm δ hδ (lt_of_le_of_lt hle hδ'))
    (hsumm δ' hδ'0 hδ')
  intro i
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ hδ hle _

/-! ## Stage 3: elementary parts, fastest first

Ordered by how quickly each part can be proved (see README for the
full ordered list).  This stage proves the algebraic facts about
`X` in the window, the first two forced-path steps (F1) and the
first case of (F2), basic bounds for `G`, the resulting bounds for
`zStar` and `h`, the end limits of `X`, `δX` and `s₁`, and the
reformulation of the two end limits of `h` as limits of `zStar`.
None of this uses the entropy machinery; the three remaining inputs
(monotonicity, continuity, end limits of `h`) are untouched. -/

/-- The left end of the window satisfies `(1/φ)² + 1/φ = 1`
(from `φ² = φ + 1`). -/
theorem inv_phi_sq_add : (1 / φ) ^ 2 + 1 / φ = 1 := by
  have hφ : φ ≠ 0 := phi_pos.ne'
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have heq : (1 / φ) ^ 2 + 1 / φ = (1 + φ) / φ ^ 2 := by
    field_simp
  rw [heq, show (1:ℝ) + φ = φ ^ 2 by rw [hsq]; ring]
  exact div_self (pow_ne_zero 2 hφ)

/-- In the window, `δ > 1/2` (since `φ < 2`). -/
theorem half_lt_of_mem_window {δ : ℝ} (hδ : δ ∈ window) : 1 / 2 < δ := by
  have hφ2 : φ < 2 := by
    have h5 : Real.sqrt 5 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    simp only [φ, Real.goldenRatio]; linarith
  have : (1:ℝ) / 2 < 1 / φ :=
    one_div_lt_one_div_of_lt phi_pos hφ2
  exact lt_trans this hδ.1

/-- In the window, `δ² + δ - 1 > 0`: the quadratic is increasing
for `δ > 0` and equals `0` at `δ = 1/φ`.  This is the numerator
of `X - 1`. -/
theorem quad_pos_of_mem_window {δ : ℝ} (hδ : δ ∈ window) :
    0 < δ ^ 2 + δ - 1 := by
  have hδ0 : 0 < δ := (window_bounds hδ).1
  have h := inv_phi_sq_add
  nlinarith [hδ.1, inv_phi_pos, hδ0,
    mul_pos (sub_pos.2 hδ.1) (add_pos hδ0 inv_phi_pos)]

/-- `X = 1/(1-δ) - 1/δ` (§2.1). -/
theorem X_eq {δ : ℝ} (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) :
    X δ = 1 / (1 - δ) - 1 / δ := by
  have h1 : (1:ℝ) - δ ≠ 0 := sub_ne_zero.2 (Ne.symm hδ1)
  unfold X
  field_simp
  ring

/-- `δX = (2δ-1)/(1-δ)`. -/
theorem delta_mul_X {δ : ℝ} (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) :
    δ * X δ = (2 * δ - 1) / (1 - δ) := by
  have h1 : (1:ℝ) - δ ≠ 0 := sub_ne_zero.2 (Ne.symm hδ1)
  unfold X
  field_simp

/-- The hole end at `β = 1/δ` is `δX` (§2.2: `t(β) = δX`). -/
theorem holeEnd_inv {δ : ℝ} (hδ : δ ∈ window) :
    holeEnd (1 / δ) = δ * X δ := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  rw [delta_mul_X hδ0.ne' hδ1.ne]
  unfold holeEnd
  field_simp

/-- In the window, `δX < 1 < X` and `0 < δX` (§2.1). -/
theorem window_X_bounds {δ : ℝ} (hδ : δ ∈ window) :
    0 < δ * X δ ∧ δ * X δ < 1 ∧ 1 < X δ := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  have hhalf : 1 / 2 < δ := half_lt_of_mem_window hδ
  have hquad : 0 < δ ^ 2 + δ - 1 := quad_pos_of_mem_window hδ
  rw [delta_mul_X hδ0.ne' hδ1.ne]
  refine ⟨div_pos (by linarith) (by linarith), ?_, ?_⟩
  · rw [div_lt_one (by linarith)]; linarith [hδ.2]
  · unfold X
    rw [lt_div_iff₀ (mul_pos hδ0 (by linarith))]
    nlinarith [hquad]

/-- First forced-path step: `s₁ = (X - 1)/δ`, since `s₀ = X ≥ 1`
in the window (digit `d₀ = 1`, (F1)). -/
theorem forcedPath_one {δ : ℝ} (hδ : δ ∈ window) :
    forcedPath δ 1 = (X δ - 1) / δ := by
  have hX : 1 < X δ := (window_X_bounds hδ).2.2
  show (if 1 ≤ forcedPath δ 0 then (forcedPath δ 0 - 1) / δ
        else forcedPath δ 0 / δ) = _
  have h0 : forcedPath δ 0 = X δ := rfl
  rw [h0, if_pos hX.le]

/-- `s₁ ≥ 0` in the window. -/
theorem forcedPath_one_nonneg {δ : ℝ} (hδ : δ ∈ window) :
    0 ≤ forcedPath δ 1 := by
  rw [forcedPath_one hδ]
  exact div_nonneg (by linarith [(window_X_bounds hδ).2.2])
    (window_bounds hδ).1.le

/-- (F1), second digit: `s₁ < δX` in the window, so `d₁ = 0`.
Algebraically `δX - s₁ = (1-δ)(1-2δ²)/(δ²(1-δ))`-shaped:
the numerator factors as `(1-δ)(1-2δ²) > 0` since `δ < 2/3`. -/
theorem forcedPath_one_lt {δ : ℝ} (hδ : δ ∈ window) :
    forcedPath δ 1 < δ * X δ := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  have h1 : (0:ℝ) < 1 - 2 * δ ^ 2 := by nlinarith [hδ.2, hδ0]
  have h2 : (0:ℝ) < 1 - δ := by linarith
  have hs1 : forcedPath δ 1 = (δ ^ 2 + δ - 1) / (δ ^ 2 * (1 - δ)) := by
    rw [forcedPath_one hδ]
    unfold X
    field_simp
    ring
  rw [hs1, delta_mul_X hδ0.ne' hδ1.ne,
    div_lt_div_iff₀ (by positivity) h2]
  nlinarith [mul_pos (mul_pos h2 h2) h1]

/-- (F2), first case: `s₁ < X` in the window. -/
theorem forcedPath_one_lt_X {δ : ℝ} (hδ : δ ∈ window) :
    forcedPath δ 1 < X δ :=
  lt_trans (forcedPath_one_lt hδ)
    (by
      have hX : 1 < X δ := (window_X_bounds hδ).2.2
      have hδ1 : δ < 1 := (window_bounds hδ).2.1
      nlinarith [hX, hδ1, (window_bounds hδ).1])

/-- `1 ∈ Aδ`: the first return length is always `1`, since
`s₀ = X ≥ δX`. -/
theorem one_mem_returnSet {δ : ℝ} (hδ : δ ∈ window) :
    1 ∈ returnSet δ := by
  refine ⟨0, rfl, ?_, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  show δ * X δ ≤ X δ
  have hX : 1 < X δ := (window_X_bounds hδ).2.2
  have hδ1 : δ < 1 := (window_bounds hδ).2.1
  have h := mul_lt_mul_of_pos_right hδ1 (by linarith : (0:ℝ) < X δ)
  simpa using h.le

/-- `2 ∉ Aδ`: by (F1), `s₁ < δX`, and the guard in `returnSet`
also excludes a stop at `j = 0` being read past. -/
theorem two_not_mem_returnSet {δ : ℝ} (hδ : δ ∈ window) :
    2 ∉ returnSet δ := by
  rintro ⟨k, hk, hge, -⟩
  have hk1 : k = 1 := by omega
  subst hk1
  exact not_le.2 (forcedPath_one_lt hδ) hge

/-- Every return length is at least `1`. -/
theorem returnSet_pos {δ : ℝ} {n : ℕ} (hn : n ∈ returnSet δ) :
    1 ≤ n := by
  obtain ⟨k, rfl, -, -⟩ := hn
  omega

/-- `Gδ(z)` is summable for `0 ≤ z < 1` (geometric bound). -/
theorem summable_G {δ z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Summable (fun n : returnSet δ => z ^ (n : ℕ)) := by
  apply summable_of_norm_bounded (fun n : returnSet δ => z ^ (n : ℕ))
  · exact (summable_geometric_of_lt_one hz0 hz1).comp_injective
      Subtype.val_injective
  · intro n
    rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hz0]

/-- `z ≤ Gδ(z)` for `0 ≤ z < 1` in the window: the term `n = 1`
(which is always in `Aδ`) alone contributes `z`. -/
theorem le_G {δ z : ℝ} (hδ : δ ∈ window) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    z ≤ G δ z := by
  unfold G
  have h := Summable.le_tsum (summable_G hz0 hz1)
    (⟨1, one_mem_returnSet hδ⟩ : returnSet δ)
    (fun n _ => pow_nonneg hz0 _)
  simpa using h

/-- `Gδ(z) ≤ z/(1-z)` for `0 ≤ z < 1`: `Aδ ⊆ {1, 2, …}`, so the
sum is bounded by the full geometric series from `n = 1`. -/
theorem G_le {δ z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    G δ z ≤ z / (1 - z) := by
  unfold G
  have hbound : (∑' n : returnSet δ, z ^ (n : ℕ))
      ≤ ∑' n : ℕ, z ^ (n + 1) := by
    apply Summable.tsum_le_tsum_of_inj (fun n : returnSet δ => (n : ℕ) - 1)
    · intro a b hab
      apply Subtype.ext
      have ha := returnSet_pos a.2
      have hb := returnSet_pos b.2
      have hab' : (a : ℕ) - 1 = (b : ℕ) - 1 := hab
      omega
    · intro c _
      exact pow_nonneg hz0 _
    · intro n
      have hn := returnSet_pos n.2
      have : (n : ℕ) - 1 + 1 = (n : ℕ) := by omega
      rw [this]
    · exact summable_G hz0 hz1
    · exact (summable_geometric_of_lt_one hz0 hz1).mul_left z |>.congr
        (fun n => by rw [pow_succ'])
  refine le_trans hbound ?_
  have hsum : (∑' n : ℕ, z ^ (n + 1)) = z * (1 - z)⁻¹ := by
    calc (∑' n : ℕ, z ^ (n + 1)) = ∑' n : ℕ, z * z ^ n :=
          tsum_congr (fun n => by rw [pow_succ'])
      _ = z * ∑' n : ℕ, z ^ n := tsum_mul_left
      _ = z * (1 - z)⁻¹ := by rw [tsum_geometric_of_lt_one hz0 hz1]
  rw [hsum]
  rw [div_eq_mul_inv]

/-- `Gδ` is non-decreasing in `z` on `[0, 1)`. -/
theorem G_mono_z {δ z z' : ℝ} (hz0 : 0 ≤ z) (hle : z ≤ z')
    (hz'1 : z' < 1) : G δ z ≤ G δ z' := by
  unfold G
  apply Summable.tsum_le_tsum _ (summable_G hz0 (lt_of_le_of_lt hle hz'1))
    (summable_G (le_trans hz0 hle) hz'1)
  intro n
  exact pow_le_pow_left₀ hz0 hle _

/-- `z*(δ) ≥ 1/2` in the window: `1 = Gδ(z*) ≤ z*/(1-z*)`. -/
theorem zStar_ge_half {δ : ℝ} (hδ : δ ∈ window) :
    1 / 2 ≤ zStar δ := by
  obtain ⟨hz, hG⟩ := zStar_spec hδ
  have h := G_le (δ := δ) hz.1.le hz.2
  rw [hG] at h
  rw [le_div_iff₀ (by linarith [hz.2])] at h
  linarith

/-- `h δ ≤ log 2` in the window (from `z*(δ) ≥ 1/2`). -/
theorem h_le_log_two {δ : ℝ} (hδ : δ ∈ window) :
    h δ ≤ Real.log 2 := by
  unfold h
  have hz := zStar_ge_half hδ
  have hlog : Real.log (1 / 2 : ℝ) ≤ Real.log (zStar δ) :=
    Real.log_le_log (by norm_num) hz
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at hlog
  linarith

/-- `h δ < log (1/δ)` in the window: `dim δ < 1` and
`dim δ = h δ / log (1/δ)` (dimension-formula hypothesis). -/
theorem h_lt_log_inv {δ : ℝ} (hδ : δ ∈ window) :
    h δ < Real.log (1 / δ) := by
  obtain ⟨hformula, hdimlt, -, -, -⟩ :=
    known_lu_steiner_zou_dimension_formula hδ
  have hlog := (window_bounds hδ).2.2
  rw [hformula] at hdimlt
  exact (div_lt_one hlog).1 hdimlt

/-- `X` is continuous at every `δ ∉ {0, 1}` (rational function). -/
theorem continuousAt_X {δ : ℝ} (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) :
    ContinuousAt X δ := by
  unfold X
  apply ContinuousAt.div
  · exact (continuousAt_const.mul continuousAt_id).sub continuousAt_const
  · exact continuousAt_id.mul (continuousAt_const.sub continuousAt_id)
  · exact mul_ne_zero hδ0 (sub_ne_zero.2 (Ne.symm hδ1))

/-- Left end: `X δ → 1` as `δ ↓ 1/φ` (paper, "Limits":
"At `δ = 1/φ`, `X = 1`"). -/
theorem tendsto_X_left :
    Tendsto X (𝓝[>] (1 / φ)) (𝓝 1) := by
  have hcont := continuousAt_X inv_phi_pos.ne'
    (by
      have hφ : (1:ℝ) < φ := by
        have h5 : (1:ℝ) < Real.sqrt 5 := by
          rw [Real.lt_sqrt (by norm_num)]; norm_num
        simp only [φ, Real.goldenRatio]; linarith
      exact ne_of_lt (by
        rw [div_lt_one phi_pos]; exact hφ))
  have hval : X (1 / φ) = 1 := by
    have hφ1 : (1:ℝ) / φ ≠ 1 := by
      have hφ : (1:ℝ) < φ := by
        have h5 : (1:ℝ) < Real.sqrt 5 := by
          rw [Real.lt_sqrt (by norm_num)]; norm_num
        simp only [φ, Real.goldenRatio]; linarith
      exact ne_of_lt (by rw [div_lt_one phi_pos]; exact hφ)
    rw [X_eq inv_phi_pos.ne' hφ1]
    have h1 : (1:ℝ) - 1 / φ = (1 / φ) ^ 2 := by
      linarith [inv_phi_sq_add]
    have hinv : (1:ℝ) / (1 / φ) ^ 2 = φ ^ 2 := by
      field_simp
    rw [h1, hinv, one_div_one_div]
    have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
    linarith
  have hlim : Tendsto X (𝓝[>] (1 / φ)) (𝓝 (X (1 / φ))) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  rwa [hval] at hlim

/-- Right end: `X δ → 3/2` as `δ ↑ 2/3` (paper, "Limits"). -/
theorem tendsto_X_right :
    Tendsto X (𝓝[<] (2 / 3 : ℝ)) (𝓝 (3 / 2)) := by
  have hcont := continuousAt_X (δ := (2 / 3 : ℝ)) (by norm_num) (by norm_num)
  have hval : X (2 / 3 : ℝ) = 3 / 2 := by norm_num [X]
  have hlim : Tendsto X (𝓝[<] (2 / 3 : ℝ)) (𝓝 (X (2 / 3))) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  rwa [hval] at hlim

/-- Right end: `δX → 1` as `δ ↑ 2/3` (the hole closes). -/
theorem tendsto_delta_mul_X_right :
    Tendsto (fun δ => δ * X δ) (𝓝[<] (2 / 3 : ℝ)) (𝓝 1) := by
  have h : Tendsto (fun δ => δ * X δ) (𝓝[<] (2 / 3 : ℝ))
      (𝓝 ((2 / 3 : ℝ) * X (2 / 3))) :=
    (continuousAt_id.mul
      (continuousAt_X (δ := (2 / 3 : ℝ)) (by norm_num)
        (by norm_num))).tendsto.mono_left nhdsWithin_le_nhds
  have hval : (2 / 3 : ℝ) * X (2 / 3) = 1 := by norm_num [X]
  rwa [hval] at h

/-- Left end: `s₁(δ) = (X δ - 1)/δ → 0` as `δ ↓ 1/φ`
(paper, "Limits": after an R-step the state is at most
`β(X-1) → 0`; here `s₁` is that state). -/
theorem tendsto_forcedPath_one_left :
    Tendsto (fun δ => forcedPath δ 1) (𝓝[>] (1 / φ)) (𝓝 0) := by
  have hev : (fun δ => forcedPath δ 1)
      =ᶠ[𝓝[>] (1 / φ)] fun δ => (X δ - 1) / δ := by
    have hmem : ∀ᶠ δ in 𝓝[>] (1 / φ), δ ∈ window := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Iio_mem_nhds inv_phi_lt_two_thirds] with δ hδ hgt
      exact ⟨hgt, hδ⟩
    filter_upwards [hmem] with δ hδ
    exact forcedPath_one hδ
  refine Tendsto.congr' hev.symm ?_
  have hnum : Tendsto (fun δ => X δ - 1) (𝓝[>] (1 / φ)) (𝓝 0) := by
    have := tendsto_X_left.sub_const 1
    simpa only [Pi.div_def, Pi.sub_def, Pi.neg_def, sub_self, neg_zero, zero_div] using this
  have hden : Tendsto (fun δ : ℝ => δ) (𝓝[>] (1 / φ))
      (𝓝 (1 / φ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have := hnum.div hden inv_phi_pos.ne'
  simpa only [Pi.div_def, Pi.sub_def, Pi.neg_def, sub_self, neg_zero, zero_div] using this

/-- The left end limit of `h` is the statement `z*(δ) → 1`:
`h = -log z*` and `z* ∈ (0,1)` in the window. -/
theorem tendsto_h_left_iff :
    Tendsto h (𝓝[>] (1 / φ)) (𝓝 0)
      ↔ Tendsto zStar (𝓝[>] (1 / φ)) (𝓝 1) := by
  constructor
  · intro hh
    have hev : zStar =ᶠ[𝓝[>] (1 / φ)] fun δ => Real.exp (-(h δ)) := by
      have hmem : ∀ᶠ δ in 𝓝[>] (1 / φ), δ ∈ window := by
        rw [eventually_nhdsWithin_iff]
        filter_upwards [Iio_mem_nhds inv_phi_lt_two_thirds] with δ hδ hgt
        exact ⟨hgt, hδ⟩
      filter_upwards [hmem] with δ hδ
      have hz := (zStar_spec hδ).1
      unfold h
      rw [neg_neg, Real.exp_log hz.1]
    refine Tendsto.congr' hev.symm ?_
    have hneg : Tendsto (fun δ => -(h δ)) (𝓝[>] (1 / φ)) (𝓝 0) := by
      simpa only [Pi.div_def, Pi.sub_def, Pi.neg_def, sub_self, neg_zero, zero_div] using hh.neg
    have := (Real.continuous_exp.tendsto 0).comp hneg
    simpa only [Pi.div_def, Pi.sub_def, Pi.neg_def, sub_self, neg_zero, zero_div, Function.comp_def, Real.exp_zero, Real.log_one] using this
  · intro hz
    have hev : h =ᶠ[𝓝[>] (1 / φ)] fun δ => -Real.log (zStar δ) :=
      Eventually.of_forall (fun δ => rfl)
    refine Tendsto.congr' hev.symm ?_
    have hlog : Tendsto (fun δ => Real.log (zStar δ))
        (𝓝[>] (1 / φ)) (𝓝 0) := by
      have hcont : ContinuousAt Real.log 1 :=
        Real.continuousAt_log (by norm_num)
      have := hcont.tendsto.comp hz
      simpa only [Pi.div_def, Pi.sub_def, Pi.neg_def, sub_self, neg_zero, zero_div, Function.comp_def, Real.exp_zero, Real.log_one] using this
    simpa using hlog.neg

/-- The right end limit of `h` is the statement `z*(δ) → 2/3`. -/
theorem tendsto_h_right_iff :
    Tendsto h (𝓝[<] (2 / 3 : ℝ)) (𝓝 (Real.log (3 / 2)))
      ↔ Tendsto zStar (𝓝[<] (2 / 3 : ℝ)) (𝓝 (2 / 3)) := by
  constructor
  · intro hh
    have hev : zStar =ᶠ[𝓝[<] (2 / 3 : ℝ)]
        fun δ => Real.exp (-(h δ)) := by
      have hmem : ∀ᶠ δ in 𝓝[<] (2 / 3 : ℝ), δ ∈ window := by
        rw [eventually_nhdsWithin_iff]
        filter_upwards [Ioi_mem_nhds inv_phi_lt_two_thirds] with δ hδ hlt
        exact ⟨hδ, hlt⟩
      filter_upwards [hmem] with δ hδ
      have hz := (zStar_spec hδ).1
      unfold h
      rw [neg_neg, Real.exp_log hz.1]
    refine Tendsto.congr' hev.symm ?_
    have hneg : Tendsto (fun δ => -(h δ)) (𝓝[<] (2 / 3 : ℝ))
        (𝓝 (-(Real.log (3 / 2)))) := hh.neg
    have := (Real.continuous_exp.tendsto _).comp hneg
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 3 / 2)] at this
    norm_num at this ⊢
    exact this
  · intro hz
    have hev : h =ᶠ[𝓝[<] (2 / 3 : ℝ)]
        fun δ => -Real.log (zStar δ) :=
      Eventually.of_forall (fun δ => rfl)
    refine Tendsto.congr' hev.symm ?_
    have hlog : Tendsto (fun δ => Real.log (zStar δ))
        (𝓝[<] (2 / 3 : ℝ)) (𝓝 (Real.log (2 / 3))) := by
      have hcont : ContinuousAt Real.log (2 / 3 : ℝ) :=
        Real.continuousAt_log (by norm_num)
      exact hcont.tendsto.comp hz
    have hval : -Real.log (2 / 3 : ℝ) = Real.log (3 / 2) := by
      rw [← Real.log_inv]
      norm_num
    rw [← hval]
    exact hlog.neg

/-- Shift invariance of the coding set: if `e ∈ Ωδ` then the
shifted sequence is in `Ωδ` (the constraints at `k+1`). -/
theorem codingSet_shift {δ : ℝ} {e : ℕ → ℕ} (he : e ∈ codingSet δ) :
    (fun i => e (i + 1)) ∈ codingSet δ := by
  obtain ⟨he01, hege⟩ := he
  refine ⟨fun i => he01 (i + 1), fun k => ?_⟩
  have h := hege (k + 1)
  have hsum : (∑' i, ((fun i => e (i + 1)) (k + i) : ℝ) * δ ^ (i + 1))
      = ∑' i, (e (k + 1 + i) : ℝ) * δ ^ (i + 1) := by
    apply tsum_congr
    intro i
    have : k + i + 1 = k + 1 + i := by omega
    simp only []
    rw [this]
  rw [hsum]
  exact h


/-- Initial gap: every return length other than `1` is at least
`3` (since `2 ∉ Aδ` by (F1)). -/
theorem returnSet_gap_three {δ : ℝ} (hδ : δ ∈ window)
    {n : ℕ} (hn : n ∈ returnSet δ) : n = 1 ∨ 3 ≤ n := by
  have h1 := returnSet_pos hn
  have h2 : n ≠ 2 := by
    rintro rfl
    exact two_not_mem_returnSet hδ hn
  omega

/-- Gap bound for `G`: if every return length is `1` or at least
`m ≥ 2`, then `Gδ(z) ≤ z + z^m/(1-z)` for `0 ≤ z < 1`.
This is the estimate behind the left end limit (paper, "Limits":
`1 = Gδ(z) ≤ z + z₀^m/(1-z₀^m)` with the return gap `m → ∞`). -/
theorem G_le_of_gap {δ z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    {m : ℕ} (hm : 2 ≤ m)
    (hgap : ∀ n ∈ returnSet δ, n = 1 ∨ m ≤ n) :
    G δ z ≤ z + z ^ m / (1 - z) := by
  unfold G
  set g : ℕ → ℝ := fun k => if k = 0 then z else z ^ (m + k - 1) with hg
  have hgsumm : Summable g := by
    apply summable_of_norm_bounded (fun k => z ^ k)
      (summable_geometric_of_lt_one hz0 hz1)
    intro k
    rw [Real.norm_eq_abs]
    by_cases hk : k = 0
    · simp only [hg, hk, if_true, pow_zero]
      rw [abs_of_nonneg hz0]
      linarith
    · simp only [hg, if_neg hk]
      rw [abs_pow, abs_of_nonneg hz0]
      apply pow_le_pow_of_le_one hz0 hz1.le
      omega
  have hbound : (∑' n : returnSet δ, z ^ (n : ℕ)) ≤ ∑' k, g k := by
    apply Summable.tsum_le_tsum_of_inj
      (fun n : returnSet δ => if (n : ℕ) = 1 then 0 else (n : ℕ) - m + 1)
    · intro a b hab
      apply Subtype.ext
      have ha := hgap a a.2
      have hb := hgap b b.2
      by_cases ha1 : (a : ℕ) = 1 <;> by_cases hb1 : (b : ℕ) = 1 <;>
        simp only [ha1, hb1, if_true, if_false] at hab
      · rw [ha1, hb1]
      · rcases hb with h | h
        · exact absurd h hb1
        · omega
      · rcases ha with h | h
        · exact absurd h ha1
        · omega
      · rcases ha with h | ha' <;> rcases hb with h' | hb'
        · exact absurd h ha1
        · exact absurd h ha1
        · exact absurd h' hb1
        · omega
    · intro c _
      by_cases hc : c = 0
      · simp [hg, hc, hz0]
      · simp only [hg, if_neg hc]
        exact pow_nonneg hz0 _
    · intro n
      by_cases hn1 : (n : ℕ) = 1
      · simp [hn1, hg]
      · have hn := hgap n n.2
        rcases hn with h | hn'
        · exact absurd h hn1
        · have he : (n : ℕ) - m + 1 ≠ 0 := by omega
          simp only [hn1, if_false, hg, if_neg he]
          have hexp : m + ((n : ℕ) - m + 1) - 1 = (n : ℕ) := by omega
          rw [hexp]
    · exact summable_G hz0 hz1
    · exact hgsumm
  refine le_trans hbound ?_
  have hsum : (∑' k, g k) = z + z ^ m / (1 - z) := by
    have hsplit := Summable.sum_add_tsum_nat_add 1 hgsumm
    simp only [Finset.sum_range_one] at hsplit
    rw [← hsplit]
    have hg0 : g 0 = z := by simp [hg]
    have htail : (∑' k, g (k + 1)) = ∑' k, z ^ (m + k) := by
      apply tsum_congr
      intro k
      simp only [hg, if_neg (Nat.succ_ne_zero k)]
      congr 1
    have hgeo : (∑' k, z ^ (m + k)) = z ^ m * (1 - z)⁻¹ := by
      calc (∑' k, z ^ (m + k)) = ∑' k, z ^ m * z ^ k :=
            tsum_congr (fun k => by rw [pow_add])
        _ = z ^ m * ∑' k, z ^ k := tsum_mul_left
        _ = z ^ m * (1 - z)⁻¹ := by
            rw [tsum_geometric_of_lt_one hz0 hz1]
    rw [hg0, htail, hgeo, div_eq_mul_inv]
  rw [hsum]


/-! ## Stage 4: (F2) in general, with the stopping guard

Item 2 of the ordered list in the README.  The paper's (F2) says
`sₖ < X` for `k ≥ 1` along the forced path, which stops when
`sₖ ∈ [δX, 1)`.  The formal `forcedPath` continues the recursion
past the stop by the `L` branch, and there (F2) fails (a stopped
state `s ∈ [δX, 1)` is sent to `s/δ ≥ X`).  So every statement
below carries the guard "no stop before index `k`", exactly as in
the definition of `returnSet`. -/

/-- One forced-path step from an `R` state: if `1 ≤ sₖ` then
`sₖ₊₁ = (sₖ - 1)/δ` (digit `dₖ = 1`). -/
theorem forcedPath_succ_of_ge_one {δ : ℝ} {k : ℕ}
    (hk : 1 ≤ forcedPath δ k) :
    forcedPath δ (k + 1) = (forcedPath δ k - 1) / δ := by
  show (if 1 ≤ forcedPath δ k then (forcedPath δ k - 1) / δ
        else forcedPath δ k / δ) = _
  rw [if_pos hk]

/-- One forced-path step from a state below `1`:
`sₖ₊₁ = sₖ/δ`.  In the paper this is the `L` step, used when
`sₖ < δX`; the formal recursion also applies it to a stopped
state `sₖ ∈ [δX, 1)`, which is why the guard matters below. -/
theorem forcedPath_succ_of_lt_one {δ : ℝ} {k : ℕ}
    (hk : forcedPath δ k < 1) :
    forcedPath δ (k + 1) = forcedPath δ k / δ := by
  show (if 1 ≤ forcedPath δ k then (forcedPath δ k - 1) / δ
        else forcedPath δ k / δ) = _
  rw [if_neg (not_le.2 hk)]

/-- One forced-path step from an `L` state: if `sₖ < δX`
(hence `sₖ < 1` in the window) then `sₖ₊₁ = sₖ/δ`
(digit `dₖ = 0`). -/
theorem forcedPath_succ_of_lt_delta_mul_X {δ : ℝ} (hδ : δ ∈ window)
    {k : ℕ} (hk : forcedPath δ k < δ * X δ) :
    forcedPath δ (k + 1) = forcedPath δ k / δ :=
  forcedPath_succ_of_lt_one
    (lt_trans hk (window_X_bounds hδ).2.1)

/-- (F2) in general, guarded: before any stop, every state
`sₖ` with `k ≥ 1` satisfies `0 ≤ sₖ < X`.  The guard is
`∀ j < k, sⱼ ∉ [δX, 1)`; without it the statement is false for
the formal recursion (see the section comment).  Proof by
induction: an `R` step lands below `s₁ < X`, and an `L` step
from `sₖ < δX` lands below `(δX)/δ = X`. -/
theorem forcedPath_nonneg_lt_X {δ : ℝ} (hδ : δ ∈ window)
    {k : ℕ} (hk : 1 ≤ k)
    (hguard : ∀ j < k, forcedPath δ j ∉ Set.Ico (δ * X δ) 1) :
    0 ≤ forcedPath δ k ∧ forcedPath δ k < X δ := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact ⟨forcedPath_one_nonneg hδ, forcedPath_one_lt_X hδ⟩
    · have ih' := ih hkpos (fun j hj => hguard j (lt_trans hj (Nat.lt_succ_self k)))
      have hnotstop : forcedPath δ k ∉ Set.Ico (δ * X δ) 1 :=
        hguard k (Nat.lt_succ_self k)
      rcases le_or_lt 1 (forcedPath δ k) with hR | hL
      · rw [forcedPath_succ_of_ge_one hR]
        refine ⟨div_nonneg (by linarith) hδ0.le, ?_⟩
        have hlt : (forcedPath δ k - 1) / δ < (X δ - 1) / δ :=
          (div_lt_div_iff_of_pos_right hδ0).2 (by linarith [ih'.2])
        rw [← forcedPath_one hδ] at hlt
        exact lt_trans hlt (forcedPath_one_lt_X hδ)
      · have hlt : forcedPath δ k < δ * X δ := by
          by_contra hge
          exact hnotstop ⟨le_of_not_gt hge, hL⟩
        rw [forcedPath_succ_of_lt_one hL]
        refine ⟨div_nonneg ih'.1 hδ0.le, ?_⟩
        have hlt2 : forcedPath δ k / δ < (δ * X δ) / δ :=
          (div_lt_div_iff_of_pos_right hδ0).2 hlt
        rwa [mul_div_cancel_left₀ _ hδ0.ne'] at hlt2

/-- Guarded range for every index, including `k = 0`
(where `s₀ = X`): before any stop, `0 ≤ sₖ ≤ X`. -/
theorem forcedPath_nonneg_le_X {δ : ℝ} (hδ : δ ∈ window)
    {k : ℕ}
    (hguard : ∀ j < k, forcedPath δ j ∉ Set.Ico (δ * X δ) 1) :
    0 ≤ forcedPath δ k ∧ forcedPath δ k ≤ X δ := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hX : 1 < X δ := (window_X_bounds hδ).2.2
    have h0 : forcedPath δ 0 = X δ := rfl
    rw [h0]
    exact ⟨by linarith, le_refl _⟩
  · have h := forcedPath_nonneg_lt_X hδ hkpos hguard
    exact ⟨h.1, h.2.le⟩

/-- After an `R` step the state is at most `s₁`, guarded:
if `1 ≤ sₖ` and there was no stop before `k`, then
`sₖ₊₁ ≤ s₁`, with equality at `k = 0`.  This is the paper's
use of (F2) in Theorem A(1): "if `n ∈ Aδ` is followed by an
R-step, then `sₙ ≤ β(X-1) = s₁` by (F2)". -/
theorem forcedPath_succ_le_one_of_ge_one {δ : ℝ} (hδ : δ ∈ window)
    {k : ℕ}
    (hguard : ∀ j < k, forcedPath δ j ∉ Set.Ico (δ * X δ) 1)
    (hk : 1 ≤ forcedPath δ k) :
    forcedPath δ (k + 1) ≤ forcedPath δ 1 := by
  obtain ⟨hδ0, -, -⟩ := window_bounds hδ
  have hle : forcedPath δ k ≤ X δ :=
    (forcedPath_nonneg_le_X hδ hguard).2
  rw [forcedPath_succ_of_ge_one hk, forcedPath_one hδ]
  exact (div_le_div_iff_of_pos_right hδ0).2 (by linarith)

/-- Return-set form of the previous lemma: if `k + 1 ∈ Aδ`
and the return state `sₖ` is an `R` state (`1 ≤ sₖ`), then
the next state satisfies `sₖ₊₁ ≤ s₁`.  (If instead
`sₖ ∈ [δX, 1)` the path stops and the paper defines no next
state; the formal recursion would send it to `sₖ/δ ≥ X`.) -/
theorem forcedPath_succ_le_one_of_mem_returnSet {δ : ℝ}
    (hδ : δ ∈ window) {k : ℕ} (hk : k + 1 ∈ returnSet δ)
    (hR : 1 ≤ forcedPath δ k) :
    forcedPath δ (k + 1) ≤ forcedPath δ 1 := by
  obtain ⟨k', hk', -, hguard⟩ := hk
  have : k' = k := by omega
  subst this
  exact forcedPath_succ_le_one_of_ge_one hδ hguard hR

/-- Iteration of `L` steps: if every state `sⱼ` for
`1 ≤ j < k` is an `L` state (`sⱼ < δX`), then
`sₖ = s₁ / δ^(k-1)`.  This is the growth formula behind the
left-end return gap (ordered-list item 4): starting from the
small state `s₁`, each `L` step multiplies by `β = 1/δ`. -/
theorem forcedPath_eq_one_div_pow {δ : ℝ} (hδ : δ ∈ window)
    {k : ℕ} (hk : 1 ≤ k)
    (hL : ∀ j, 1 ≤ j → j < k → forcedPath δ j < δ * X δ) :
    forcedPath δ k = forcedPath δ 1 / δ ^ (k - 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · have ih' := ih hkpos (fun j hj1 hjk => hL j hj1 (lt_trans hjk (Nat.lt_succ_self k)))
      have hstep : forcedPath δ (k + 1) = forcedPath δ k / δ :=
        forcedPath_succ_of_lt_delta_mul_X hδ (hL k hkpos (Nat.lt_succ_self k))
      rw [hstep, ih']
      have hexp : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hexp, pow_succ]
      rw [div_div]

/-! ## Stage 4 (continued): right-continuity of the coding set

Item 3 of the ordered list: `Ωδ = ⋂_{δ<δ'<1} Ωδ'`.  The paper
uses this for right-continuity of `h` (§3, "Continuous": the
decreasing family `Ωδ'` as `δ' ↓ δ`).  The inclusion `⊆` is
`codingSet_mono`; the reverse inclusion is dominated convergence
for the constraint series (Tannery's theorem in Mathlib). -/

/-- The constraint series of the coding set is right-continuous
in `δ`: for `e` with values in `{0,1}` and `0 ≤ δ < 1`,
`∑ᵢ e_{k+i} r^{i+1} → ∑ᵢ e_{k+i} δ^{i+1}` as `r ↓ δ`.
Dominated by the geometric series at `q = (δ+1)/2`. -/
theorem tendsto_coding_sum {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {e : ℕ → ℕ} (he01 : ∀ i, e i ≤ 1) (k : ℕ) :
    Tendsto (fun r => ∑' i, (e (k + i) : ℝ) * r ^ (i + 1))
      (𝓝[>] δ) (𝓝 (∑' i, (e (k + i) : ℝ) * δ ^ (i + 1))) := by
  set q : ℝ := (δ + 1) / 2 with hq
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q < 1 := by linarith
  have hδq : δ < q := by linarith
  apply tendsto_tsum_of_dominated_convergence
    (bound := fun i => q ^ (i + 1))
  · exact (summable_geometric_of_lt_one hq0 hq1).mul_left q |>.congr
      (fun i => by rw [pow_succ'])
  · intro i
    have hcont : ContinuousAt
        (fun r => (e (k + i) : ℝ) * r ^ (i + 1)) δ :=
      continuousAt_const.mul (continuousAt_id.pow _)
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  · have hev : ∀ᶠ r in 𝓝[>] δ, δ < r ∧ r ≤ q := by
      have h1 : ∀ᶠ r in 𝓝[>] δ, r ≤ q := by
        rw [eventually_nhdsWithin_iff]
        filter_upwards [Iic_mem_nhds hδq] with r hr _
        exact hr
      have h2 : ∀ᶠ r in 𝓝[>] δ, δ < r := self_mem_nhdsWithin
      exact h2.and h1
    filter_upwards [hev] with r hr i
    obtain ⟨hrδ, hrq⟩ := hr
    have hr0 : 0 ≤ r := le_trans hδ0 hrδ.le
    have he1 : (e (k + i) : ℝ) ≤ 1 := by exact_mod_cast he01 (k + i)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (e (k + i) : ℝ)),
      abs_pow, abs_of_nonneg hr0]
    calc (e (k + i) : ℝ) * r ^ (i + 1)
        ≤ 1 * q ^ (i + 1) :=
          mul_le_mul he1 (pow_le_pow_left₀ hr0 hrq _)
            (pow_nonneg hr0 _) (by norm_num)
      _ = q ^ (i + 1) := one_mul _

/-- Right-continuity of the coding set (ordered-list item 3):
for `0 ≤ δ < 1`,
`Ωδ = ⋂_{δ' ∈ (δ, 1)} Ωδ'`.  The paper states this for the
window; the proof only needs `0 ≤ δ < 1`.  (The intersection
must be restricted to `δ' < 1`: for `δ' ≥ 1` the constraint
series diverges and the formal `tsum` is `0`.) -/
theorem codingSet_eq_biInter {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    codingSet δ = ⋂ δ' ∈ Set.Ioo δ 1, codingSet δ' := by
  ext e
  simp only [Set.mem_iInter]
  constructor
  · intro he δ' hδ'
    exact codingSet_mono hδ0 hδ'.1.le hδ'.2 he
  · intro he
    have hmid : (δ + 1) / 2 ∈ Set.Ioo δ 1 := by
      constructor <;> linarith
    have he01 : ∀ i, e i ≤ 1 := (he _ hmid).1
    refine ⟨he01, fun k => ?_⟩
    have htend := tendsto_coding_sum hδ0 hδ1 he01 k
    have hev : ∀ᶠ r in 𝓝[>] δ,
        (1:ℝ) ≤ ∑' i, (e (k + i) : ℝ) * r ^ (i + 1) := by
      have h1 : ∀ᶠ r in 𝓝[>] δ, r < 1 := by
        rw [eventually_nhdsWithin_iff]
        filter_upwards [Iio_mem_nhds hδ1] with r hr _
        exact hr
      filter_upwards [self_mem_nhdsWithin, h1] with r hrδ hr1
      exact (he r ⟨hrδ, hr1⟩).2 k
    exact le_of_tendsto_of_tendsto tendsto_const_nhds htend hev

/-! ## Stage 4 (continued): the left-end return gap and limit

Ordered-list items 4 and 5.  As `δ ↓ 1/φ`, the state after the
first `R` step, `s₁(δ)`, tends to `0` (stage 3), and every
return length other than `1` is eventually at least any given
`M`: the first return state at index `≥ 2` is reached from
`s₁` by `L` steps only (stage 4 formula `sₖ = s₁/δ^(k-1)`),
so reaching `δX > 1/2` from a tiny `s₁` takes many steps.
Then `1 = Gδ(z*) ≤ z* + z*^M/(1-z*)` (stage 3 gap bound)
forces `z*(δ) → 1`, i.e. `h δ → 0`. -/

/-- Return gap from a small first state: if
`s₁ ≤ (1/2)^(M+1)` then every return length is `1` or at
least `M`.  Proof: take the least index `k₀ ≥ 2` with
`s_{k₀} ≥ δX` and no earlier stop; all states `s₁, …, s_{k₀-1}`
are `L` states, so `s_{k₀} = s₁/δ^(k₀-1)`, and
`δX > 1/2`, `δ > 1/2` give `s₁ > (1/2)^(M+1)` whenever
`k₀ + 1 < M`. -/
theorem returnSet_gap_of_small {δ : ℝ} (hδ : δ ∈ window)
    {M : ℕ} (hs1 : forcedPath δ 1 ≤ (1 / 2) ^ (M + 1)) :
    ∀ n ∈ returnSet δ, n = 1 ∨ M ≤ n := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  have hhalf : 1 / 2 < δ := half_lt_of_mem_window hδ
  have hδX : 1 / 2 < δ * X δ := by
    have hX : 1 < X δ := (window_X_bounds hδ).2.2
    nlinarith [hhalf, hX, hδ0]
  intro n hn
  obtain ⟨k, rfl, hge, hguard⟩ := hn
  by_cases hk0 : k = 0
  · left; omega
  right
  by_contra hM
  push_neg at hM
  have hk2 : 2 ≤ k := by
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k
      · exact absurd rfl hk0
      · exact absurd hge (not_le.2 (forcedPath_one_lt hδ))
    · exact h
  -- The least return index `≥ 2` (with the stopping guard).
  set P : ℕ → Prop := fun k₀ =>
    2 ≤ k₀ ∧ δ * X δ ≤ forcedPath δ k₀ ∧
      ∀ j < k₀, forcedPath δ j ∉ Set.Ico (δ * X δ) 1 with hP
  have hex : ∃ k₀, P k₀ := ⟨k, hk2, hge, hguard⟩
  obtain ⟨hk₀2, hk₀ge, hk₀guard⟩ := Nat.find_spec hex
  have hk₀le : Nat.find hex ≤ k := Nat.find_min' hex ⟨hk2, hge, hguard⟩
  -- Before `k₀`, every state from `s₁` on is an `L` state.
  have hL : ∀ j, 1 ≤ j → j < Nat.find hex →
      forcedPath δ j < δ * X δ := by
    intro j hj1 hjk
    by_contra hgej
    push_neg at hgej
    rcases Nat.eq_or_lt_of_le hj1 with rfl | hj2
    · exact absurd hgej (not_le.2 (forcedPath_one_lt hδ))
    · exact Nat.find_min hex hjk
        ⟨hj2, hgej, fun i hi => hk₀guard i (lt_trans hi hjk)⟩
  have hformula : forcedPath δ (Nat.find hex)
      = forcedPath δ 1 / δ ^ (Nat.find hex - 1) :=
    forcedPath_eq_one_div_pow hδ (by omega) hL
  have hpow_pos : (0:ℝ) < δ ^ (Nat.find hex - 1) :=
    pow_pos hδ0 _
  have hle : δ * X δ * δ ^ (Nat.find hex - 1)
      ≤ forcedPath δ 1 := by
    rw [hformula] at hk₀ge
    exact (le_div_iff₀ hpow_pos).1 hk₀ge
  have hpow_ge : (1 / 2 : ℝ) ^ M ≤ δ ^ (Nat.find hex - 1) := by
    calc (1 / 2 : ℝ) ^ M ≤ (1 / 2) ^ (Nat.find hex - 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ δ ^ (Nat.find hex - 1) :=
          pow_le_pow_left₀ (by norm_num) hhalf.le _
  have hgt : (1 / 2 : ℝ) ^ (M + 1) < forcedPath δ 1 := by
    calc (1 / 2 : ℝ) ^ (M + 1) = (1 / 2) * (1 / 2) ^ M := by
          rw [pow_succ']
      _ < δ * X δ * (1 / 2) ^ M :=
          mul_lt_mul_of_pos_right hδX (by positivity)
      _ ≤ δ * X δ * δ ^ (Nat.find hex - 1) :=
          mul_le_mul_of_nonneg_left hpow_ge (by positivity)
      _ ≤ forcedPath δ 1 := hle
  exact absurd hs1 (not_le.2 hgt)

/-- The return gap tends to infinity at the left end: for
every `M`, eventually as `δ ↓ 1/φ` (inside the window) every
return length is `1` or at least `M`.  This is the paper's
`m(δ) → ∞` ("Limits"), stated without naming `m(δ)`. -/
theorem eventually_returnSet_gap (M : ℕ) :
    ∀ᶠ δ in 𝓝[>] (1 / φ), δ ∈ window ∧
      ∀ n ∈ returnSet δ, n = 1 ∨ M ≤ n := by
  have hwindow : ∀ᶠ δ in 𝓝[>] (1 / φ), δ ∈ window := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds inv_phi_lt_two_thirds] with δ hδ hgt
    exact ⟨hgt, hδ⟩
  have hsmall : ∀ᶠ δ in 𝓝[>] (1 / φ),
      forcedPath δ 1 < (1 / 2) ^ (M + 1) :=
    tendsto_forcedPath_one_left.eventually
      (gt_mem_nhds (by positivity))
  filter_upwards [hwindow, hsmall] with δ hδ hs1
  exact ⟨hδ, returnSet_gap_of_small hδ hs1.le⟩

/-- Left end limit of the entropy: `h δ → 0` as `δ ↓ 1/φ`
(paper, Theorem 3.2(3), "Limits").  Via the stage 3
reformulation it is enough to show `z*(δ) → 1`: if
`z* ≤ 1 - ε` then the gap bound
`1 = Gδ(z*) ≤ z* + z*^M/(1-z*)` is contradicted for large
`M`, and the return gap is eventually at least `M`. -/
theorem tendsto_h_left : Tendsto h (𝓝[>] (1 / φ)) (𝓝 0) := by
  rw [tendsto_h_left_iff, Metric.tendsto_nhds]
  intro ε hε
  set ε' : ℝ := min ε (1 / 2) with hε'
  have hε'pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'le : ε' ≤ ε := min_le_left _ _
  have hε'half : ε' ≤ 1 / 2 := min_le_right _ _
  -- Choose `M ≥ 2` with `(1-ε')^M < ε'^2`.
  have htend : Tendsto (fun M : ℕ => (1 - ε') ^ M) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  obtain ⟨M₀, hM₀⟩ :=
    (htend.eventually (gt_mem_nhds (by positivity : (0:ℝ) < ε' ^ 2))).exists
  set M : ℕ := M₀ + 2 with hM
  have hM2 : 2 ≤ M := by omega
  have hpow : (1 - ε') ^ M < ε' ^ 2 :=
    lt_of_le_of_lt
      (pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)) hM₀
  filter_upwards [eventually_returnSet_gap M] with δ hδgap
  obtain ⟨hδ, hgap⟩ := hδgap
  obtain ⟨hz, hG⟩ := zStar_spec hδ
  rw [Real.dist_eq, abs_of_nonpos (by linarith [hz.2])]
  by_contra hcon
  push_neg at hcon
  -- `z* ≤ 1 - ε'`, contradicting the gap bound.
  have hzle : zStar δ ≤ 1 - ε' := by linarith
  have hbound := G_le_of_gap (δ := δ) hz.1.le hz.2 hM2 hgap
  rw [hG] at hbound
  have hfrac : zStar δ ^ M / (1 - zStar δ) < ε' := by
    have h1 : zStar δ ^ M / (1 - zStar δ)
        ≤ (1 - ε') ^ M / ε' := by
      calc zStar δ ^ M / (1 - zStar δ)
          ≤ (1 - ε') ^ M / (1 - zStar δ) := by
            apply div_le_div_of_nonneg_right
              (pow_le_pow_left₀ hz.1.le hzle _) (by linarith [hz.2])
        _ ≤ (1 - ε') ^ M / ε' :=
            div_le_div_of_nonneg_left
              (pow_nonneg (by linarith) _) hε'pos (by linarith)
    refine lt_of_le_of_lt h1 ?_
    rw [div_lt_iff₀ hε'pos]
    calc (1 - ε') ^ M < ε' ^ 2 := hpow
      _ = ε' * ε' := by ring
  linarith

/-- Left end limit of the dimension: `dim δ → 0` as
`δ ↓ 1/φ`, from `tendsto_h_left` and the stage 2 reduction.
This is one of the four components of Theorem 3.2(3). -/
theorem tendsto_dim_left :
    Tendsto dim (𝓝[>] (1 / φ)) (𝓝 0) :=
  tendsto_dim_left_of_tendsto_h tendsto_h_left

/-! ## Stage 4 (continued): identity (F3)

Ordered-list item 6: `Gδ(δ) = δX + δ^{n*}(1 - s_{n*-1})` if
the forced path stops at `s_{n*-1} ∈ [δX, 1)`, and
`Gδ(δ) = δX` if it never stops (paper §4, (F3)).  Proof by
summing the digit expansion of `X` along the forced path. -/

/-- The forced-path digit `dₖ`: `1` on an `R` state
(`sₖ ≥ 1`), `0` otherwise.  At a stopping state
`sₖ ∈ [δX, 1)` the paper defines no digit; the formal value
is `0`, which is what makes (F3) come out as stated. -/
noncomputable def digit (δ : ℝ) (k : ℕ) : ℝ :=
  if 1 ≤ forcedPath δ k then 1 else 0

/-- One step of the digit expansion: `sₖ = dₖ + δ sₖ₊₁`,
for every `k` (including past a stop, for the formal path). -/
theorem forcedPath_eq_digit_add {δ : ℝ} (hδ0 : δ ≠ 0) (k : ℕ) :
    forcedPath δ k = digit δ k + δ * forcedPath δ (k + 1) := by
  by_cases hk : 1 ≤ forcedPath δ k
  · rw [forcedPath_succ_of_ge_one hk]
    unfold digit
    rw [if_pos hk]
    field_simp
    ring
  · push_neg at hk
    rw [forcedPath_succ_of_lt_one hk]
    unfold digit
    rw [if_neg (not_le.2 hk)]
    field_simp
    ring

/-- Finite digit expansion of `X` along the forced path:
`X = ∑_{k<N} dₖ δ^k + δ^N s_N` for every `N`. -/
theorem X_eq_sum_digit {δ : ℝ} (hδ0 : δ ≠ 0) (N : ℕ) :
    X δ = (∑ k ∈ Finset.range N, digit δ k * δ ^ k)
      + δ ^ N * forcedPath δ N := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero,
      one_mul, zero_add]
    rfl
  | succ N ih =>
    rw [Finset.sum_range_succ, ih,
      forcedPath_eq_digit_add hδ0 N]
    ring

/-- `Gδ(z)` as a series over all indices, with an indicator:
`Gδ(z) = ∑' k, (if k+1 ∈ Aδ then z^{k+1} else 0)`.
This is the form in which (F3) is proved, by comparing the
indicator termwise with the digit expansion. -/
theorem G_eq_tsum_indicator {δ z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    G δ z = ∑' k : ℕ, (if k + 1 ∈ returnSet δ then z ^ (k + 1) else 0) := by
  unfold G
  have h1 : (∑' n : returnSet δ, z ^ (n : ℕ))
      = ∑' n : ℕ, (if n ∈ returnSet δ then z ^ n else 0) := by
    have hsub := tsum_subtype_eq_of_support_subset
      (f := fun n : ℕ => if n ∈ returnSet δ then z ^ n else 0)
      (s := returnSet δ) (by
        intro n hn
        by_contra hnot
        exact hn (by simp [hnot]))
    rw [← hsub]
    apply tsum_congr
    intro n
    simp [n.2]
  rw [h1]
  have h0 : (if (0:ℕ) ∈ returnSet δ then z ^ 0 else 0) = 0 := by
    rw [if_neg]
    rintro ⟨k, hk, -, -⟩
    omega
  have hsumm : Summable
      (fun n : ℕ => if n ∈ returnSet δ then z ^ n else 0) := by
    apply summable_of_norm_bounded (fun n : ℕ => z ^ n)
      (summable_geometric_of_lt_one hz0 hz1)
    intro n
    by_cases hn : n ∈ returnSet δ
    · rw [if_pos hn, Real.norm_eq_abs, abs_pow, abs_of_nonneg hz0]
    · rw [if_neg hn, norm_zero]
      exact pow_nonneg hz0 _
  have hsplit := Summable.sum_add_tsum_nat_add 1 hsumm
  simp only [Finset.sum_range_one, h0, zero_add] at hsplit
  rw [← hsplit]

/-- Before a stop, the return indicator is the digit:
if there was no stop before `k` and `sₖ` is not itself a
stopping state, then
`(if k+1 ∈ Aδ then δ^{k+1} else 0) = dₖ δ^{k+1}`. -/
theorem indicator_eq_digit {δ : ℝ} (hδ : δ ∈ window) {k : ℕ}
    (hguard : ∀ j < k, forcedPath δ j ∉ Set.Ico (δ * X δ) 1)
    (hk : forcedPath δ k ∉ Set.Ico (δ * X δ) 1) :
    (if k + 1 ∈ returnSet δ then δ ^ (k + 1) else 0)
      = digit δ k * δ ^ (k + 1) := by
  have hδX1 : δ * X δ < 1 := (window_X_bounds hδ).2.1
  by_cases hR : 1 ≤ forcedPath δ k
  · have hmem : k + 1 ∈ returnSet δ :=
      ⟨k, rfl, le_trans hδX1.le hR, hguard⟩
    unfold digit
    rw [if_pos hmem, if_pos hR, one_mul]
  · push_neg at hR
    have hlt : forcedPath δ k < δ * X δ := by
      by_contra hge
      exact hk ⟨le_of_not_gt hge, hR⟩
    have hnotmem : k + 1 ∉ returnSet δ := by
      rintro ⟨k', hk', hge, -⟩
      have : k' = k := by omega
      subst this
      exact absurd hge (not_le.2 hlt)
    unfold digit
    rw [if_neg hnotmem, if_neg (not_le.2 hR), zero_mul]

/-- After a stop there are no more returns: if `sⱼ` stopped
for some `j < k`, then `k + 1 ∉ Aδ` (the guard in
`returnSet`). -/
theorem not_mem_returnSet_of_stopped_before {δ : ℝ} {j k : ℕ}
    (hjk : j < k) (hj : forcedPath δ j ∈ Set.Ico (δ * X δ) 1) :
    k + 1 ∉ returnSet δ := by
  rintro ⟨k', hk', -, hguard⟩
  have : k' = k := by omega
  subst this
  exact hguard j hjk hj

/-- (F3), stopping case: if the forced path stops at
`s_{k*} ∈ [δX, 1)` with no earlier stop, then
`Gδ(δ) = δX + δ^{k*+1}(1 - s_{k*})`
(paper: `n* = k*+1`). -/
theorem G_delta_eq_of_stop {δ : ℝ} (hδ : δ ∈ window) {kstar : ℕ}
    (hstop : forcedPath δ kstar ∈ Set.Ico (δ * X δ) 1)
    (hguard : ∀ j < kstar, forcedPath δ j ∉ Set.Ico (δ * X δ) 1) :
    G δ δ = δ * X δ + δ ^ (kstar + 1) * (1 - forcedPath δ kstar) := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  rw [G_eq_tsum_indicator hδ0.le hδ1]
  have htsum : (∑' k : ℕ,
        (if k + 1 ∈ returnSet δ then δ ^ (k + 1) else 0))
      = ∑ k ∈ Finset.range (kstar + 1),
          (if k + 1 ∈ returnSet δ then δ ^ (k + 1) else 0) := by
    apply tsum_eq_sum
    intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    rw [if_neg (not_mem_returnSet_of_stopped_before
      (by omega : kstar < k) hstop)]
  rw [htsum, Finset.sum_range_succ]
  have hlast : (if kstar + 1 ∈ returnSet δ
        then δ ^ (kstar + 1) else 0) = δ ^ (kstar + 1) := by
    rw [if_pos ⟨kstar, rfl, hstop.1, hguard⟩]
  rw [hlast]
  have hsum : (∑ k ∈ Finset.range kstar,
        (if k + 1 ∈ returnSet δ then δ ^ (k + 1) else 0))
      = δ * ∑ k ∈ Finset.range kstar, digit δ k * δ ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_range] at hk
    rw [indicator_eq_digit hδ
      (fun j hj => hguard j (lt_trans hj hk)) (hguard k hk)]
    ring
  rw [hsum]
  have hX := X_eq_sum_digit hδ0.ne' kstar
  linear_combination -δ * hX

/-- (F3), non-stopping case: if the forced path never stops,
then `Gδ(δ) = δX`.  The indicator series is the digit series,
whose partial sums are `δX - δ^{N+1} s_N` with `s_N ≤ X`. -/
theorem G_delta_eq_of_never_stop {δ : ℝ} (hδ : δ ∈ window)
    (hnever : ∀ k, forcedPath δ k ∉ Set.Ico (δ * X δ) 1) :
    G δ δ = δ * X δ := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  have hdigit : ∀ k, 0 ≤ digit δ k ∧ digit δ k ≤ 1 := by
    intro k
    unfold digit
    split <;> constructor <;> norm_num
  have hsumm : Summable (fun k => digit δ k * δ ^ k) := by
    apply summable_of_norm_bounded (fun k => δ ^ k)
      (summable_geometric_of_lt_one hδ0.le hδ1)
    intro k
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (hdigit k).1, abs_pow, abs_of_nonneg hδ0.le]
    calc digit δ k * δ ^ k ≤ 1 * δ ^ k :=
          mul_le_mul_of_nonneg_right (hdigit k).2 (pow_nonneg hδ0.le _)
      _ = δ ^ k := one_mul _
  have htsum_eq : (∑' k, digit δ k * δ ^ k) = X δ := by
    have hpartial : Tendsto
        (fun N => ∑ k ∈ Finset.range N, digit δ k * δ ^ k)
        atTop (𝓝 (X δ)) := by
      have hrem : Tendsto (fun N => δ ^ N * forcedPath δ N)
          atTop (𝓝 0) := by
        apply squeeze_zero_norm (a := fun N => X δ * δ ^ N)
        · intro N
          have hb := forcedPath_nonneg_le_X (k := N) hδ
            (fun j _ => hnever j)
          rw [Real.norm_eq_abs, abs_mul, abs_pow,
            abs_of_nonneg hδ0.le, abs_of_nonneg hb.1]
          calc δ ^ N * forcedPath δ N ≤ δ ^ N * X δ :=
                mul_le_mul_of_nonneg_left hb.2 (pow_nonneg hδ0.le _)
            _ = X δ * δ ^ N := by ring
        · have h := tendsto_pow_atTop_nhds_zero_of_lt_one
            hδ0.le hδ1
          have := h.const_mul (X δ)
          simpa using this
      have heq : (fun N => ∑ k ∈ Finset.range N, digit δ k * δ ^ k)
          = fun N => X δ - δ ^ N * forcedPath δ N := by
        funext N
        have hX := X_eq_sum_digit hδ0.ne' N
        linarith
      rw [heq]
      have hlim : Tendsto (fun N => X δ - δ ^ N * forcedPath δ N)
          atTop (𝓝 (X δ - 0)) := tendsto_const_nhds.sub hrem
      simpa using hlim
    exact tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat hpartial
  rw [G_eq_tsum_indicator hδ0.le hδ1]
  have hind : (∑' k : ℕ,
        (if k + 1 ∈ returnSet δ then δ ^ (k + 1) else 0))
      = ∑' k : ℕ, digit δ k * δ ^ (k + 1) := by
    apply tsum_congr
    intro k
    exact indicator_eq_digit hδ (fun j _ => hnever j) (hnever k)
  rw [hind]
  have hfactor : (∑' k : ℕ, digit δ k * δ ^ (k + 1))
      = δ * ∑' k : ℕ, digit δ k * δ ^ k := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    ring
  rw [hfactor, htsum_eq]

/-- The two bounds behind the right end limit, from (F3):
in the window, `δX ≤ Gδ(δ) ≤ 1`.  (Paper §4.2:
`κ = 1 - Gδ(δ)` satisfies `0 ≤ |H| - κ ≤ δ^{n*}|H|` with
`|H| = 1 - δX`; here only the resulting bounds are needed.) -/
theorem G_delta_bounds {δ : ℝ} (hδ : δ ∈ window) :
    δ * X δ ≤ G δ δ ∧ G δ δ ≤ 1 := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  by_cases hstop : ∃ k, forcedPath δ k ∈ Set.Ico (δ * X δ) 1
  · -- Least stopping index, so the guard holds before it.
    obtain ⟨hkstop, hkguard⟩ : forcedPath δ (Nat.find hstop)
        ∈ Set.Ico (δ * X δ) 1 ∧
        ∀ j < Nat.find hstop,
          forcedPath δ j ∉ Set.Ico (δ * X δ) 1 :=
      ⟨Nat.find_spec hstop, fun j hj => Nat.find_min hstop hj⟩
    rw [G_delta_eq_of_stop hδ hkstop hkguard]
    have hterm_nonneg : 0 ≤ δ ^ (Nat.find hstop + 1)
        * (1 - forcedPath δ (Nat.find hstop)) :=
      mul_nonneg (pow_nonneg hδ0.le _) (by linarith [hkstop.2])
    have hterm_le : δ ^ (Nat.find hstop + 1)
        * (1 - forcedPath δ (Nat.find hstop)) ≤ 1 - δ * X δ := by
      calc δ ^ (Nat.find hstop + 1)
            * (1 - forcedPath δ (Nat.find hstop))
          ≤ 1 * (1 - δ * X δ) :=
            mul_le_mul (pow_le_one₀ hδ0.le hδ1.le)
              (by linarith [hkstop.1]) (by linarith [hkstop.2])
              (by norm_num)
        _ = 1 - δ * X δ := one_mul _
    constructor <;> linarith
  · push_neg at hstop
    rw [G_delta_eq_of_never_stop hδ hstop]
    exact ⟨le_refl _, (window_X_bounds hδ).2.1.le⟩

/-! ## Stage 4 (continued): the right end limit

Ordered-list item 7: `h δ → log (3/2)` as `δ ↑ 2/3`, i.e.
`z*(δ) → 2/3`.  From (F3), `δX ≤ Gδ(δ) ≤ 1` and `δX → 1`,
so `Gδ(δ) → 1 = Gδ(z*)`; since the `n = 1` term alone gives
`|Gδ(w) - Gδ(z)| ≥ |w - z|` for `z ≤ w`, this forces
`z*(δ) → 2/3`. -/

/-- The `n = 1` term of `Gδ` (always present, since
`1 ∈ Aδ`) gives a lower Lipschitz bound in the argument:
for `0 ≤ z ≤ w < 1` in the window,
`w - z ≤ Gδ(w) - Gδ(z)`. -/
theorem G_sub_ge {δ z w : ℝ} (hδ : δ ∈ window)
    (hz0 : 0 ≤ z) (hzw : z ≤ w) (hw1 : w < 1) :
    w - z ≤ G δ w - G δ z := by
  have hz1 : z < 1 := lt_of_le_of_lt hzw hw1
  have hw0 : 0 ≤ w := le_trans hz0 hzw
  unfold G
  rw [← Summable.tsum_sub (summable_G hw0 hw1) (summable_G hz0 hz1)]
  have h := Summable.le_tsum
    ((summable_G hw0 hw1).sub (summable_G hz0 hz1))
    (⟨1, one_mem_returnSet hδ⟩ : returnSet δ)
    (fun n _ => sub_nonneg.2 (pow_le_pow_left₀ hz0 hzw _))
  simpa using h

/-- `Gδ(δ) → 1` as `δ ↑ 2/3`, by squeezing
`δX ≤ Gδ(δ) ≤ 1` (from (F3)) against `δX → 1`. -/
theorem tendsto_G_delta_right :
    Tendsto (fun δ => G δ δ) (𝓝[<] (2 / 3 : ℝ)) (𝓝 1) := by
  have hwindow : ∀ᶠ δ in 𝓝[<] (2 / 3 : ℝ), δ ∈ window := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioi_mem_nhds inv_phi_lt_two_thirds] with δ hδ hlt
    exact ⟨hδ, hlt⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_delta_mul_X_right tendsto_const_nhds
  · filter_upwards [hwindow] with δ hδ
    exact (G_delta_bounds hδ).1
  · filter_upwards [hwindow] with δ hδ
    exact (G_delta_bounds hδ).2

/-- Right end limit of the entropy: `h δ → log (3/2)` as
`δ ↑ 2/3` (paper, Theorem 3.2(3), "Limits").  Via the stage 3
reformulation, `z*(δ) → 2/3`: if `z*` stayed `ε` away from
`2/3`, the lower Lipschitz bound for `Gδ` would contradict
`Gδ(δ) → 1 = Gδ(z*)` and `Gδ(δ) ≤ 1`. -/
theorem tendsto_h_right :
    Tendsto h (𝓝[<] (2 / 3 : ℝ)) (𝓝 (Real.log (3 / 2))) := by
  rw [tendsto_h_right_iff, Metric.tendsto_nhds]
  intro ε hε
  have hwindow : ∀ᶠ δ in 𝓝[<] (2 / 3 : ℝ), δ ∈ window := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioi_mem_nhds inv_phi_lt_two_thirds] with δ hδ hlt
    exact ⟨hδ, hlt⟩
  have hδclose : ∀ᶠ δ in 𝓝[<] (2 / 3 : ℝ),
      dist δ (2 / 3 : ℝ) < ε / 2 := by
    have hlim : Tendsto (fun δ : ℝ => δ) (𝓝[<] (2 / 3 : ℝ))
        (𝓝 (2 / 3)) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    exact Metric.tendsto_nhds.1 hlim (ε / 2) (by linarith)
  have hGclose : ∀ᶠ δ in 𝓝[<] (2 / 3 : ℝ),
      dist (G δ δ) 1 < ε / 2 :=
    Metric.tendsto_nhds.1 tendsto_G_delta_right (ε / 2) (by linarith)
  filter_upwards [hwindow, hδclose, hGclose] with δ hδ hδc hGc
  obtain ⟨hz, hG⟩ := zStar_spec hδ
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  rw [Real.dist_eq] at hδc hGc ⊢
  by_contra hcon
  push_neg at hcon
  have hδabs : |δ - 2 / 3| < ε / 2 := hδc
  have hGabs : |G δ δ - 1| < ε / 2 := hGc
  have hGle : G δ δ ≤ 1 := (G_delta_bounds hδ).2
  rcases le_or_lt (zStar δ) (2 / 3) with hcase | hcase
  · -- `z* ≤ 2/3 - ε < δ`, contradicting `Gδ(δ) ≤ 1 = Gδ(z*)`.
    have hzle : zStar δ ≤ 2 / 3 - ε := by
      have : |zStar δ - 2 / 3| = 2 / 3 - zStar δ := by
        rw [abs_of_nonpos (by linarith)]
        ring
      linarith
    have hδgt : 2 / 3 - ε / 2 < δ := by
      have := neg_lt_of_abs_lt hδabs
      linarith
    have hsub := G_sub_ge hδ hz.1.le (by linarith : zStar δ ≤ δ) hδ1
    rw [hG] at hsub
    linarith
  · -- `z* ≥ 2/3 + ε > δ`, contradicting `Gδ(δ) → 1`.
    have hzge : 2 / 3 + ε ≤ zStar δ := by
      have : |zStar δ - 2 / 3| = zStar δ - 2 / 3 :=
        abs_of_nonneg (by linarith)
      linarith
    have hδlt : δ < 2 / 3 := hδ.2
    have hsub := G_sub_ge hδ hδ0.le (by linarith : δ ≤ zStar δ) hz.2
    rw [hG] at hsub
    have hGgt : 1 - ε / 2 < G δ δ := by
      have := neg_lt_of_abs_lt hGabs
      linarith
    linarith

/-- Right end limit of the dimension: `dim δ → 1` as
`δ ↑ 2/3`, from `tendsto_h_right` and the stage 2 reduction.
This is one of the four components of Theorem 3.2(3). -/
theorem tendsto_dim_right :
    Tendsto dim (𝓝[<] (2 / 3 : ℝ)) (𝓝 1) :=
  tendsto_dim_right_of_tendsto_h tendsto_h_right

/-! ## Stage 5: word counts and topological entropy (list item 8, first part)

Item 8 of the ordered list: monotonicity of `h`.  The paper's route
is `Ωδ ⊆ Ωδ'` (proved in stage 2) plus "`h δ` is the topological
entropy of `Ωδ`".  This stage builds the entropy side from scratch:
word counts `Nn` of the coding set, their monotonicity in `δ`,
submultiplicativity `N_{m+n} ≤ N_m N_n` (shift invariance), and
Fekete's lemma giving `entropy δ = lim (1/n) log Nn`, which is
non-decreasing in `δ`.  The remaining step of item 8 is the
identification `entropy δ = h δ` via the first-return decomposition
`∑ Nn zⁿ = Q(z) ∑ⱼ Gδ(z)ʲ`; that is not done yet. -/

/-- Shift by `m`: if `e ∈ Ωδ` then `i ↦ e (m + i)` is in `Ωδ`
(the constraints at `k + m`).  Generalises `codingSet_shift`. -/
theorem codingSet_shift_add {δ : ℝ} {e : ℕ → ℕ} (he : e ∈ codingSet δ)
    (m : ℕ) : (fun i => e (m + i)) ∈ codingSet δ := by
  obtain ⟨he01, hege⟩ := he
  refine ⟨fun i => he01 (m + i), fun k => ?_⟩
  have h := hege (m + k)
  have hsum : (∑' i, ((fun i => e (m + i)) (k + i) : ℝ) * δ ^ (i + 1))
      = ∑' i, (e (m + k + i) : ℝ) * δ ^ (i + 1) := by
    apply tsum_congr
    intro i
    have : m + (k + i) = m + k + i := by omega
    simp only []
    rw [this]
  rw [hsum]
  exact h

/-- The set of length-`n` words of the coding set `Ωδ`: prefixes of
elements of `Ωδ`.  Its cardinality is the paper's `Nn` (§3). -/
def wordSet (δ : ℝ) (n : ℕ) : Set (Fin n → ℕ) :=
  {w | ∃ e ∈ codingSet δ, ∀ i : Fin n, w i = e i}

/-- The word count `Nn` of `Ωδ` (§3). -/
noncomputable def wordCount (δ : ℝ) (n : ℕ) : ℕ := (wordSet δ n).ncard

/-- Words are binary, so there are only finitely many. -/
theorem wordSet_finite (δ : ℝ) (n : ℕ) : (wordSet δ n).Finite := by
  refine Set.Finite.subset (s := Set.univ.pi (fun _ : Fin n => ({0, 1} : Set ℕ))) ?_ ?_
  · exact Set.Finite.pi (fun _ => Set.toFinite _)
  · intro w hw i _
    obtain ⟨e, he, hwe⟩ := hw
    have hi : w i ≤ 1 := by rw [hwe i]; exact he.1 i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

/-- The constant sequence `1` is in `Ωδ` for `1/2 ≤ δ < 1`:
each constraint sum is `δ/(1-δ) ≥ 1`. -/
theorem const_one_mem_codingSet {δ : ℝ} (hδ : 1 / 2 ≤ δ) (hδ1 : δ < 1) :
    (fun _ => 1) ∈ codingSet δ := by
  refine ⟨fun _ => le_refl 1, fun k => ?_⟩
  have hδ0 : 0 ≤ δ := by linarith
  have hsum : (∑' i, (((fun _ => 1) (k + i) : ℕ) : ℝ) * δ ^ (i + 1))
      = δ / (1 - δ) := by
    have h1 : (∑' i, (((fun _ => 1) (k + i) : ℕ) : ℝ) * δ ^ (i + 1))
        = ∑' i, δ * δ ^ i := by
      apply tsum_congr
      intro i
      simp [pow_succ]
      ring
    rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hδ0 hδ1, div_eq_mul_inv]
  rw [hsum]
  rw [le_div_iff₀ (by linarith : (0:ℝ) < 1 - δ)]
  linarith

/-- `Nn ≥ 1` in the window (the all-`1` word occurs). -/
theorem wordCount_pos {δ : ℝ} (hδ : 1 / 2 ≤ δ) (hδ1 : δ < 1) (n : ℕ) :
    0 < wordCount δ n := by
  rw [wordCount, Set.ncard_pos (wordSet_finite δ n)]
  exact ⟨fun _ => 1, fun _ => 1, const_one_mem_codingSet hδ hδ1,
    fun _ => rfl⟩

/-- Word counts are non-decreasing in `δ`: `Ωδ ⊆ Ωδ'` gives
`wordSet δ n ⊆ wordSet δ' n` (stage 2 inclusion). -/
theorem wordCount_mono {δ δ' : ℝ} (hδ : 0 ≤ δ) (hle : δ ≤ δ')
    (hδ' : δ' < 1) (n : ℕ) : wordCount δ n ≤ wordCount δ' n := by
  apply Set.ncard_le_ncard _ (wordSet_finite δ' n)
  intro w hw
  obtain ⟨e, he, hwe⟩ := hw
  exact ⟨e, codingSet_mono hδ hle hδ' he, hwe⟩

/-- Submultiplicativity of word counts: a word of length `m + n`
splits into its first `m` letters and its last `n` letters, the
latter being a word of the shifted sequence.  Hence
`N_{m+n} ≤ N_m * N_n`, for every `δ`. -/
theorem wordCount_add_le (δ : ℝ) (m n : ℕ) :
    wordCount δ (m + n) ≤ wordCount δ m * wordCount δ n := by
  have hle : (wordSet δ (m + n)).ncard
      ≤ (wordSet δ m ×ˢ wordSet δ n).ncard := by
    refine Set.ncard_le_ncard_of_injOn
      (fun w => (fun i : Fin m => w (Fin.castAdd n i),
        fun j : Fin n => w (Fin.natAdd m j))) ?_ ?_
      (Set.Finite.prod (wordSet_finite δ m) (wordSet_finite δ n))
    · intro w hw
      obtain ⟨e, he, hwe⟩ := hw
      constructor
      · exact ⟨e, he, fun i => hwe (Fin.castAdd n i)⟩
      · refine ⟨fun i => e (m + i), codingSet_shift_add he m, fun j => ?_⟩
        have h1 : w (Fin.natAdd m j) = e (Fin.natAdd m j) := hwe _
        have h2 : ((Fin.natAdd m j : Fin (m + n)) : ℕ) = m + j := by
          simp [Fin.natAdd]
        show w (Fin.natAdd m j) = e (m + j)
        rw [h1, h2]
    · intro w _ w' _ h
      simp only [Prod.mk.injEq] at h
      have hw : Fin.append (fun i : Fin m => w (Fin.castAdd n i))
          (fun j : Fin n => w (Fin.natAdd m j)) = w :=
        Fin.append_castAdd_natAdd
      have hw' : Fin.append (fun i : Fin m => w' (Fin.castAdd n i))
          (fun j : Fin n => w' (Fin.natAdd m j)) = w' :=
        Fin.append_castAdd_natAdd
      rw [← hw, ← hw', h.1, h.2]
  have hprod : (wordSet δ m ×ˢ wordSet δ n).ncard
      = wordCount δ m * wordCount δ n := by
    rw [wordCount, wordCount, ← Nat.card_coe_set_eq,
      ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      Nat.card_congr (Equiv.Set.prod _ _), Nat.card_prod]
  rwa [hprod] at hle

/-- `log Nn` is subadditive in the window, where `Nn ≥ 1`. -/
theorem subadditive_log_wordCount {δ : ℝ} (hδ : 1 / 2 ≤ δ)
    (hδ1 : δ < 1) :
    Subadditive (fun n => Real.log (wordCount δ n)) := by
  intro m n
  have hm := wordCount_pos hδ hδ1 m
  have hn := wordCount_pos hδ hδ1 n
  have hle := wordCount_add_le δ m n
  calc Real.log (wordCount δ (m + n))
      ≤ Real.log (wordCount δ m * wordCount δ n) := by
        apply Real.log_le_log (by exact_mod_cast wordCount_pos hδ hδ1 _)
        exact_mod_cast hle
    _ = Real.log (wordCount δ m) + Real.log (wordCount δ n) := by
        rw [Real.log_mul (by positivity) (by positivity)]

/-- The topological entropy of `Ωδ`, as the Fekete limit
`lim (1/n) log Nn` (paper, §3: `limsup (1/n) log Nn = h(δ)`;
the limit exists by subadditivity).  Defined as the infimum of
`(log Nn)/n` over `n ≥ 1`, matching `Subadditive.lim`. -/
noncomputable def entropy (δ : ℝ) : ℝ :=
  sInf ((fun n : ℕ => Real.log (wordCount δ n) / n) '' Set.Ici 1)

/-- Fekete's lemma: `(1/n) log Nn → entropy δ` in the window. -/
theorem tendsto_log_wordCount_div {δ : ℝ} (hδ : 1 / 2 ≤ δ)
    (hδ1 : δ < 1) :
    Tendsto (fun n : ℕ => Real.log (wordCount δ n) / n) atTop
      (𝓝 (entropy δ)) := by
  have hsub := subadditive_log_wordCount hδ hδ1
  have hbdd : BddBelow (Set.range
      (fun n : ℕ => Real.log (wordCount δ n) / n)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    apply div_nonneg _ (Nat.cast_nonneg n)
    apply Real.log_nonneg
    exact_mod_cast wordCount_pos hδ hδ1 n
  have hlim := hsub.tendsto_lim hbdd
  have heq : hsub.lim = entropy δ := by rw [Subadditive.lim, entropy]
  rwa [heq] at hlim

/-- Entropy is non-negative in the window. -/
theorem entropy_nonneg {δ : ℝ} (hδ : 1 / 2 ≤ δ) (hδ1 : δ < 1) :
    0 ≤ entropy δ := by
  apply le_csInf
  · exact ⟨Real.log (wordCount δ 1) / 1, ⟨1, le_refl 1, by simp⟩⟩
  · rintro _ ⟨n, -, rfl⟩
    apply div_nonneg _ (Nat.cast_nonneg n)
    apply Real.log_nonneg
    exact_mod_cast wordCount_pos hδ hδ1 n

/-- Entropy is non-decreasing in `δ` on `[1/2, 1)`: each
`(log Nn)/n` is, by `wordCount_mono`, and the infimum preserves
the inequality.  This is the entropy half of the paper's
monotonicity argument; identifying `entropy δ` with `h δ`
(first-return decomposition) remains. -/
theorem entropy_mono {δ δ' : ℝ} (hδ : 1 / 2 ≤ δ) (hle : δ ≤ δ')
    (hδ' : δ' < 1) : entropy δ ≤ entropy δ' := by
  have hδ0 : 0 ≤ δ := by linarith
  have hbdd : BddBelow ((fun n : ℕ =>
      Real.log (wordCount δ n) / n) '' Set.Ici 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, -, rfl⟩
    apply div_nonneg _ (Nat.cast_nonneg n)
    apply Real.log_nonneg
    exact_mod_cast wordCount_pos hδ (lt_of_le_of_lt hle hδ') n
  apply le_csInf
  · exact ⟨Real.log (wordCount δ' 1) / 1, ⟨1, le_refl 1, by simp⟩⟩
  · rintro _ ⟨n, hn, rfl⟩
    calc entropy δ ≤ Real.log (wordCount δ n) / n := by
          exact csInf_le hbdd ⟨n, hn, rfl⟩
      _ ≤ Real.log (wordCount δ' n) / n := by
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
          have hpos : (0 : ℝ) < wordCount δ n := by
            exact_mod_cast wordCount_pos hδ (lt_of_le_of_lt hle hδ') n
          apply Real.log_le_log hpos
          exact_mod_cast wordCount_mono hδ0 hle hδ' n

/-- Constraint series of a binary sequence are summable for
`0 ≤ δ < 1`. -/
theorem summable_coding_terms {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {e : ℕ → ℕ} (he : ∀ i, e i ≤ 1) (k : ℕ) :
    Summable (fun i => (e (k + i) : ℝ) * δ ^ (i + 1)) := by
  apply summable_of_norm_bounded (fun i => δ ^ (i + 1))
  · exact (summable_geometric_of_lt_one hδ0 hδ1).mul_left δ |>.congr
      (fun i => by rw [pow_succ'])
  · intro i
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hδ0]
    have he1 : (e (k + i) : ℝ) ≤ 1 := by exact_mod_cast he (k + i)
    have hpow : (0 : ℝ) ≤ δ ^ (i + 1) := pow_nonneg hδ0 _
    calc |(e (k + i) : ℝ)| * δ ^ (i + 1)
        ≤ 1 * δ ^ (i + 1) := by
          apply mul_le_mul_of_nonneg_right _ hpow
          rw [abs_of_nonneg (by positivity)]; exact he1
      _ = δ ^ (i + 1) := one_mul _

/-- Extend a word by `1`s.  This maximises every constraint sum,
so it is the best chance for the word to occur in `Ωδ`. -/
def extendOne {n : ℕ} (w : Fin n → ℕ) : ℕ → ℕ :=
  fun i => if h : i < n then w ⟨i, h⟩ else 1

/-- Finite characterisation of words: `w` occurs in `Ωδ` iff `w`
is binary and its extension by `1`s lies in `Ωδ`.  (Forward:
the extension dominates any realising sequence termwise.
Backward: the extension itself realises `w`.)  This reduces
word membership to finitely many strict/non-strict comparisons
in the tail, the input for right-continuity of word counts. -/
theorem mem_wordSet_iff_extendOne {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {n : ℕ} {w : Fin n → ℕ} :
    w ∈ wordSet δ n ↔ (∀ i, w i ≤ 1) ∧ extendOne w ∈ codingSet δ := by
  constructor
  · rintro ⟨e, he, hwe⟩
    have hw01 : ∀ i, w i ≤ 1 := fun i => by
      rw [hwe i]; exact he.1 i
    refine ⟨hw01, ⟨?_, ?_⟩⟩
    · intro i
      unfold extendOne
      by_cases hi : i < n
      · simp [hi]
        exact hw01 ⟨i, hi⟩
      · simp [hi]
    · intro k
      refine le_trans (he.2 k) ?_
      apply Summable.tsum_le_tsum _ (summable_coding_terms hδ0 hδ1 he.1 k)
        (summable_coding_terms hδ0 hδ1 (fun i => by
          unfold extendOne
          by_cases hi : i < n
          · simp [hi]; exact hw01 ⟨i, hi⟩
          · simp [hi]) k)
      intro i
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hδ0 _)
      by_cases hi : k + i < n
      · have h1 : extendOne w (k + i) = e (k + i) := by
          unfold extendOne
          simp [hi]
          exact hwe ⟨k + i, hi⟩
        rw [h1]
      · have h1 : extendOne w (k + i) = 1 := by
          unfold extendOne
          simp [hi]
        rw [h1]
        exact_mod_cast he.1 (k + i)
  · rintro ⟨-, hext⟩
    refine ⟨extendOne w, hext, fun i => ?_⟩
    unfold extendOne
    simp only [i.isLt, dif_pos]



/-! ## Stage 6: first-return decomposition and identification of entropy

Item 8 continued: identify `entropy δ` with `h δ`.  The paper (§3,
"First returns") decomposes every word from the full state `[0, X]`
uniquely into first-return words and a prefix of the forced path,
giving `∑ Nn zⁿ = Q(z) ∑ⱼ Gδ(z)ʲ` and `lim (1/n) log Nn = h(δ)`.
This stage builds the components in order: the `a`-coding
(`a = 1 - e`, in which the constraint is `∑ᵢ a_{k+i} δⁱ ≤ X`),
the state automaton of a word from `[0, X]`, first-return words,
and the counting recurrence for `Nn` that the decomposition gives.
The analytic step from the recurrence to `entropy δ = h δ` is
proved from the recurrence inequalities alone. -/

/-- The `a`-coding of the itinerary set: with `a = 1 - e`, the
constraint `∑ᵢ e_{k+i} δ^{i+1} ≥ 1` of `Ωδ` becomes
`∑ᵢ a_{k+i} δⁱ ≤ X` (since `δ/(1-δ) - 1 = δX`).  In this coding
`aₖ = 0` is the `L` step and `aₖ = 1` is the `R` step of §2.1,
and `∑ᵢ a_{k+i} δⁱ` is the point of `[0, X]` coded by the tail. -/
def aCodingSet (δ : ℝ) : Set (ℕ → ℕ) :=
  {a | (∀ i, a i ≤ 1) ∧
    ∀ k, ∑' i, (a (k + i) : ℝ) * δ ^ i ≤ X δ}

/-- Extend a word by `0`s (the `a`-coding analogue of `extendOne`;
it minimises every constraint sum). -/
def extendZero {n : ℕ} (w : Fin n → ℕ) : ℕ → ℕ :=
  fun i => if h : i < n then w ⟨i, h⟩ else 0

/-- Words of the `a`-coding: prefixes of elements of `aCodingSet`. -/
def aWordSet (δ : ℝ) (n : ℕ) : Set (Fin n → ℕ) :=
  {w | ∃ a ∈ aCodingSet δ, ∀ i : Fin n, w i = a i}

/-- Constraint series of the `a`-coding are summable for
`0 ≤ δ < 1`. -/
theorem summable_a_terms {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {a : ℕ → ℕ} (ha : ∀ i, a i ≤ 1) (k : ℕ) :
    Summable (fun i => (a (k + i) : ℝ) * δ ^ i) := by
  apply summable_of_norm_bounded (fun i => δ ^ i)
  · exact summable_geometric_of_lt_one hδ0 hδ1
  · intro i
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hδ0]
    have ha1 : (a (k + i) : ℝ) ≤ 1 := by exact_mod_cast ha (k + i)
    have hpow : (0 : ℝ) ≤ δ ^ i := pow_nonneg hδ0 _
    calc |(a (k + i) : ℝ)| * δ ^ i
        ≤ 1 * δ ^ i := by
          apply mul_le_mul_of_nonneg_right _ hpow
          rw [abs_of_nonneg (by positivity)]; exact ha1
      _ = δ ^ i := one_mul _

/-- The two codings are complementary: for binary `e`,
`e ∈ Ωδ ↔ (1 - e) ∈ aCodingSet δ` in the window.  The constraint
sums are related by
`∑ᵢ e_{k+i} δ^{i+1} = δ/(1-δ) - δ ∑ᵢ a_{k+i} δⁱ`
and `δ/(1-δ) - 1 = δX`. -/
theorem mem_codingSet_compl_iff {δ : ℝ} (hδ : δ ∈ window)
    {e : ℕ → ℕ} (he : ∀ i, e i ≤ 1) :
    e ∈ codingSet δ ↔ (fun i => 1 - e i) ∈ aCodingSet δ := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  have hδ0' : 0 ≤ δ := hδ0.le
  have ha01 : ∀ i, (fun i => 1 - e i) i ≤ 1 := fun i => Nat.sub_le 1 _
  have hident : δ / (1 - δ) - 1 = δ * X δ := by
    have h1δ : (1 : ℝ) - δ ≠ 0 := sub_ne_zero.2 (Ne.symm hδ1.ne)
    rw [delta_mul_X hδ0.ne' hδ1.ne]
    field_simp
    ring
  have hsum : ∀ k, (∑' i, (e (k + i) : ℝ) * δ ^ (i + 1))
      = δ / (1 - δ)
        - δ * ∑' i, (((fun i => 1 - e i) (k + i) : ℕ) : ℝ) * δ ^ i := by
    intro k
    have hterm : ∀ i, (e (k + i) : ℝ) * δ ^ (i + 1)
        = δ ^ (i + 1)
          - δ * ((((fun i => 1 - e i) (k + i) : ℕ) : ℝ) * δ ^ i) := by
      intro i
      have hcast : (((fun i => 1 - e i) (k + i) : ℕ) : ℝ)
          = 1 - (e (k + i) : ℝ) := by
        have hle : e (k + i) ≤ 1 := he (k + i)
        simp only []
        rw [Nat.cast_sub hle, Nat.cast_one]
      rw [hcast, pow_succ]
      ring
    have hgeo : Summable (fun i => δ ^ (i + 1)) :=
      (summable_geometric_of_lt_one hδ0' hδ1).mul_left δ |>.congr
        (fun i => by rw [pow_succ'])
    have hgeo_sum : (∑' i, δ ^ (i + 1)) = δ / (1 - δ) := by
      have h1 : (∑' i, δ ^ (i + 1)) = ∑' i, δ * δ ^ i :=
        tsum_congr (fun i => by rw [pow_succ'])
      rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hδ0' hδ1,
        div_eq_mul_inv]
    have ha_summ : Summable
        (fun i => δ * ((((fun i => 1 - e i) (k + i) : ℕ) : ℝ) * δ ^ i)) :=
      (summable_a_terms hδ0' hδ1 ha01 k).mul_left δ
    calc (∑' i, (e (k + i) : ℝ) * δ ^ (i + 1))
        = ∑' i, (δ ^ (i + 1)
            - δ * ((((fun i => 1 - e i) (k + i) : ℕ) : ℝ) * δ ^ i)) :=
          tsum_congr hterm
      _ = (∑' i, δ ^ (i + 1))
            - ∑' i, δ * ((((fun i => 1 - e i) (k + i) : ℕ) : ℝ)
                * δ ^ i) :=
          Summable.tsum_sub hgeo ha_summ
      _ = δ / (1 - δ)
            - δ * ∑' i, (((fun i => 1 - e i) (k + i) : ℕ) : ℝ)
                * δ ^ i := by
          rw [hgeo_sum, tsum_mul_left]
  constructor
  · rintro ⟨-, hege⟩
    refine ⟨ha01, fun k => ?_⟩
    have h := hege k
    rw [hsum k] at h
    have h2 : δ * (∑' i, (((fun i => 1 - e i) (k + i) : ℕ) : ℝ)
        * δ ^ i) ≤ δ * X δ := by linarith [hident]
    exact le_of_mul_le_mul_left h2 hδ0
  · rintro ⟨-, hage⟩
    refine ⟨he, fun k => ?_⟩
    rw [hsum k]
    have h := hage k
    have h2 : δ * (∑' i, (((fun i => 1 - e i) (k + i) : ℕ) : ℝ)
        * δ ^ i) ≤ δ * X δ :=
      mul_le_mul_of_nonneg_left h hδ0'
    linarith [hident]

/-- Finite characterisation of `a`-words, analogue of
`mem_wordSet_iff_extendOne`: `w` occurs in the `a`-coding iff
`w` is binary and its extension by `0`s lies in `aCodingSet`
(the extension minimises every constraint sum). -/
theorem mem_aWordSet_iff_extendZero {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) {n : ℕ} {w : Fin n → ℕ} :
    w ∈ aWordSet δ n ↔ (∀ i, w i ≤ 1) ∧ extendZero w ∈ aCodingSet δ := by
  constructor
  · rintro ⟨a, ha, hwa⟩
    have hw01 : ∀ i, w i ≤ 1 := fun i => by
      rw [hwa i]; exact ha.1 i
    refine ⟨hw01, ⟨?_, ?_⟩⟩
    · intro i
      unfold extendZero
      by_cases hi : i < n
      · simp [hi]
        exact hw01 ⟨i, hi⟩
      · simp [hi]
    · intro k
      refine le_trans ?_ (ha.2 k)
      apply Summable.tsum_le_tsum _ (summable_a_terms hδ0 hδ1 (fun i => by
        unfold extendZero
        by_cases hi : i < n
        · simp [hi]; exact hw01 ⟨i, hi⟩
        · simp [hi]) k) (summable_a_terms hδ0 hδ1 ha.1 k)
      intro i
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hδ0 _)
      by_cases hi : k + i < n
      · have h1 : extendZero w (k + i) = a (k + i) := by
          unfold extendZero
          simp [hi]
          exact hwa ⟨k + i, hi⟩
        rw [h1]
      · have h1 : extendZero w (k + i) = 0 := by
          unfold extendZero
          simp [hi]
        rw [h1]
        exact_mod_cast Nat.zero_le _
  · rintro ⟨-, hext⟩
    refine ⟨extendZero w, hext, fun i => ?_⟩
    unfold extendZero
    simp only [i.isLt, dif_pos]

/-- The `a`-word count equals the `e`-word count `Nn` in the
window, by the complement bijection `w ↦ 1 - w` on words
(using the two finite characterisations). -/
theorem aWordSet_ncard {δ : ℝ} (hδ : δ ∈ window) (n : ℕ) :
    (aWordSet δ n).ncard = wordCount δ n := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  have hcompl : ∀ w : Fin n → ℕ,
      extendZero (fun i => 1 - w i)
        = fun i => 1 - extendOne w i := by
    intro w
    funext i
    unfold extendZero extendOne
    by_cases hi : i < n
    · simp [hi]
    · simp [hi]
  have hcompl' : ∀ w : Fin n → ℕ,
      extendOne (fun i => 1 - w i)
        = fun i => 1 - extendZero w i := by
    intro w
    funext i
    unfold extendZero extendOne
    by_cases hi : i < n
    · simp [hi]
    · simp [hi]
  rw [wordCount]
  apply Set.ncard_congr (fun w _ => fun i => 1 - w i)
  · intro w hw
    rw [mem_aWordSet_iff_extendZero hδ0.le hδ1] at hw
    obtain ⟨hw01, hext⟩ := hw
    rw [mem_wordSet_iff_extendOne hδ0.le hδ1]
    refine ⟨fun i => Nat.sub_le 1 _, ?_⟩
    rw [hcompl']
    have hseq : (fun i => 1 - (1 - extendZero w i)) = extendZero w := by
      funext i
      have := hext.1 i
      omega
    exact (mem_codingSet_compl_iff hδ
      (fun i => Nat.sub_le 1 _)).2 (by rw [hseq]; exact hext)
  · intro w₁ w₂ hw₁ hw₂ h
    funext i
    have h1 : (fun i => 1 - w₁ i) i = (fun i => 1 - w₂ i) i := by
      rw [h]
    simp only [] at h1
    rw [mem_aWordSet_iff_extendZero hδ0.le hδ1] at hw₁ hw₂
    have ha1 := hw₁.1 i
    have ha2 := hw₂.1 i
    omega
  · intro w hw
    rw [mem_wordSet_iff_extendOne hδ0.le hδ1] at hw
    obtain ⟨hw01, hext⟩ := hw
    refine ⟨fun i => 1 - w i, ?_, ?_⟩
    · rw [mem_aWordSet_iff_extendZero hδ0.le hδ1]
      refine ⟨fun i => Nat.sub_le 1 _, ?_⟩
      rw [hcompl]
      have hbin : ∀ i, extendOne w i ≤ 1 := hext.1
      exact (mem_codingSet_compl_iff hδ hbin).1 hext
    · funext i
      simp only []
      have := hw01 i
      omega


/-- One step of the state automaton (§3, "First returns"): from
state `[0, b]`, the `L` step (`a = 0`) leads to
`[0, β min(b, δX)] = [0, min(X, b/δ)]`, and the `R` step
(`a = 1`, possible only for `b ≥ 1`) leads to `[0, β(b-1)]`. -/
noncomputable def stateStep (δ b : ℝ) (a : ℕ) : ℝ :=
  if a = 0 then min (X δ) (b / δ) else (b - 1) / δ

/-- The state sequence of an `a`-coding sequence from the full
state `[0, X]`: `stateSeq δ a 0 = X`,
`stateSeq δ a (k+1) = stateStep δ (stateSeq δ a k) (a k)`. -/
noncomputable def stateSeq (δ : ℝ) (a : ℕ → ℕ) : ℕ → ℝ
  | 0 => X δ
  | (k + 1) => stateStep δ (stateSeq δ a k) (a k)

/-- A sequence is admissible from the full state if it is binary
and every `R` step (`a k = 1`) is taken from a state `≥ 1`. -/
def admissible (δ : ℝ) (a : ℕ → ℕ) : Prop :=
  (∀ i, a i ≤ 1) ∧ ∀ k, a k = 1 → 1 ≤ stateSeq δ a k

theorem stateSeq_zero (δ : ℝ) (a : ℕ → ℕ) :
    stateSeq δ a 0 = X δ := rfl

theorem stateSeq_succ (δ : ℝ) (a : ℕ → ℕ) (k : ℕ) :
    stateSeq δ a (k + 1) = stateStep δ (stateSeq δ a k) (a k) := rfl

/-- States of an admissible sequence stay in `[0, X]` in the
window: an `L` step lands in `[0, X]` by the `min`, and an
`R` step lands at most at `s₁ = (X-1)/δ < X`. -/
theorem stateSeq_nonneg_le_X {δ : ℝ} (hδ : δ ∈ window)
    {a : ℕ → ℕ} (ha : admissible δ a) (k : ℕ) :
    0 ≤ stateSeq δ a k ∧ stateSeq δ a k ≤ X δ := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  have hX : 1 < X δ := (window_X_bounds hδ).2.2
  induction k with
  | zero =>
    rw [stateSeq_zero]
    exact ⟨by linarith, le_refl _⟩
  | succ k ih =>
    rw [stateSeq_succ]
    unfold stateStep
    by_cases hak : a k = 0
    · rw [if_pos hak]
      exact ⟨le_min (by linarith) (div_nonneg ih.1 hδ0.le),
        min_le_left _ _⟩
    · rw [if_neg hak]
      have hak1 : a k = 1 := by
        have := ha.1 k
        omega
      have hb1 : 1 ≤ stateSeq δ a k := ha.2 k hak1
      refine ⟨div_nonneg (by linarith) hδ0.le, ?_⟩
      have hle : (stateSeq δ a k - 1) / δ ≤ (X δ - 1) / δ :=
        (div_le_div_iff_of_pos_right hδ0).2 (by linarith [ih.2])
      rw [← forcedPath_one hδ] at hle
      exact le_trans hle (forcedPath_one_lt_X hδ).le

/-- The one-step inequality behind the automaton: from state
`b ∈ [0, X]`, an admissible digit `a` satisfies
`a + δ · (next state) ≤ b`, with equality for `a = 1`. -/
theorem stateStep_ineq {δ b : ℝ} (hδ : δ ∈ window)
    (_hb0 : 0 ≤ b) (_hbX : b ≤ X δ) {a : ℕ} (ha : a ≤ 1)
    (_ha1 : a = 1 → 1 ≤ b) :
    (a : ℝ) + δ * stateStep δ b a ≤ b := by
  obtain ⟨hδ0, -, -⟩ := window_bounds hδ
  unfold stateStep
  by_cases ha0 : a = 0
  · rw [if_pos ha0]
    simp only [ha0, Nat.cast_zero, zero_add]
    have hmin : min (X δ) (b / δ) ≤ b / δ := min_le_right _ _
    have h := mul_le_mul_of_nonneg_left hmin hδ0.le
    rwa [mul_div_cancel₀ b hδ0.ne'] at h
  · rw [if_neg ha0]
    have ha1' : a = 1 := by omega
    rw [ha1']
    simp only [Nat.cast_one]
    rw [mul_div_cancel₀ _ hδ0.ne']
    linarith

/-- Value recursion: `∑ᵢ a_{k+i} δⁱ = aₖ + δ ∑ᵢ a_{k+1+i} δⁱ`. -/
theorem aValue_succ {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {a : ℕ → ℕ} (ha : ∀ i, a i ≤ 1) (k : ℕ) :
    (∑' i, (a (k + i) : ℝ) * δ ^ i)
      = (a k : ℝ) + δ * ∑' i, (a (k + 1 + i) : ℝ) * δ ^ i := by
  have hsumm := summable_a_terms hδ0 hδ1 ha k
  rw [Summable.tsum_eq_zero_add hsumm]
  congr 1
  · simp
  · rw [← tsum_mul_left]
    apply tsum_congr
    intro i
    have hidx : k + (i + 1) = k + 1 + i := by omega
    rw [hidx, pow_succ]
    ring

/-- If `a ∈ aCodingSet δ` then the tail value at `k` is at most
the state at `k`, for every `k`.  Induction using the value
recursion: an `L` step uses `value ≤ X` as well as
`δ · value' ≤ state`. -/
theorem aValue_le_stateSeq {δ : ℝ} (hδ : δ ∈ window)
    {a : ℕ → ℕ} (ha : a ∈ aCodingSet δ) (k : ℕ) :
    (∑' i, (a (k + i) : ℝ) * δ ^ i) ≤ stateSeq δ a k := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  induction k with
  | zero =>
    rw [stateSeq_zero]
    have h := ha.2 0
    simpa using h
  | succ k ih =>
    have hval := aValue_succ hδ0.le hδ1 ha.1 k
    rw [stateSeq_succ]
    unfold stateStep
    by_cases hak : a k = 0
    · rw [if_pos hak]
      apply le_min (ha.2 (k + 1))
      rw [le_div_iff₀ hδ0]
      have h2 : δ * (∑' i, (a (k + 1 + i) : ℝ) * δ ^ i)
          ≤ stateSeq δ a k := by
        rw [hval] at ih
        simp only [hak, Nat.cast_zero, zero_add] at ih
        exact ih
      linarith [h2]
    · rw [if_neg hak]
      have hak1 : a k = 1 := by
        have := ha.1 k
        omega
      rw [le_div_iff₀ hδ0]
      rw [hval] at ih
      simp only [hak1, Nat.cast_one] at ih
      linarith [ih]

/-- Elements of `aCodingSet` are admissible: an `R` step needs
tail value `≥ 1`, hence state `≥ 1`. -/
theorem admissible_of_mem_aCodingSet {δ : ℝ} (hδ : δ ∈ window)
    {a : ℕ → ℕ} (ha : a ∈ aCodingSet δ) : admissible δ a := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  refine ⟨ha.1, fun k hak => ?_⟩
  have hle := aValue_le_stateSeq hδ ha k
  refine le_trans ?_ hle
  have hterm := Summable.le_tsum (summable_a_terms hδ0.le hδ1 ha.1 k) 0
    (fun i _ => by positivity)
  simp only [add_zero, pow_zero, mul_one] at hterm
  rw [hak] at hterm
  simpa using hterm

/-- Conversely, admissible sequences lie in `aCodingSet`: the
tail value at `k` is at most the state at `k` (finite partial
sums plus the discounted state, by the one-step inequality),
hence at most `X`. -/
theorem mem_aCodingSet_of_admissible {δ : ℝ} (hδ : δ ∈ window)
    {a : ℕ → ℕ} (ha : admissible δ a) : a ∈ aCodingSet δ := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  refine ⟨ha.1, fun k => ?_⟩
  have hstate := stateSeq_nonneg_le_X hδ ha
  -- Finite partial sums: `∑_{i<N} a_{k+i}δⁱ + δᴺ·state_{k+N} ≤ state_k`.
  have hpartial : ∀ N : ℕ,
      (∑ i ∈ Finset.range N, (a (k + i) : ℝ) * δ ^ i)
        + δ ^ N * stateSeq δ a (k + N) ≤ stateSeq δ a k := by
    intro N
    induction N generalizing k with
    | zero =>
      simp
    | succ N ih =>
      have hstep := stateStep_ineq hδ (hstate k).1 (hstate k).2
        (ha.1 k) (ha.2 k)
      have hih := ih (k := k + 1)
      rw [Finset.sum_range_succ']
      have hsum_eq : (∑ i ∈ Finset.range N, (a (k + (i + 1)) : ℝ)
            * δ ^ (i + 1))
          = δ * ∑ i ∈ Finset.range N, (a (k + 1 + i) : ℝ) * δ ^ i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hidx : k + (i + 1) = k + 1 + i := by omega
        rw [hidx, pow_succ]
        ring
      have hidx2 : k + (N + 1) = k + 1 + N := by omega
      rw [hsum_eq, hidx2, pow_succ]
      have hstate_succ : stateSeq δ a (k + 1)
          = stateStep δ (stateSeq δ a k) (a k) := stateSeq_succ δ a k
      have hmul : δ * ((∑ i ∈ Finset.range N, (a (k + 1 + i) : ℝ)
              * δ ^ i)
            + δ ^ N * stateSeq δ a (k + 1 + N))
          ≤ δ * stateSeq δ a (k + 1) :=
        mul_le_mul_of_nonneg_left hih hδ0.le
      simp only [add_zero, pow_zero, mul_one]
      rw [hstate_succ] at hmul
      linarith [hstep, hmul]
  have hle_partial : ∀ N : ℕ,
      (∑ i ∈ Finset.range N, (a (k + i) : ℝ) * δ ^ i)
        ≤ stateSeq δ a k := by
    intro N
    have h := hpartial N
    have hnonneg : 0 ≤ δ ^ N * stateSeq δ a (k + N) :=
      mul_nonneg (pow_nonneg hδ0.le N) (hstate (k + N)).1
    linarith
  have htendsto := (summable_a_terms hδ0.le hδ1 ha.1 k).hasSum
    |>.tendsto_sum_nat
  have hvalue_le : (∑' i, (a (k + i) : ℝ) * δ ^ i)
      ≤ stateSeq δ a k :=
    le_of_tendsto_of_tendsto' htendsto tendsto_const_nhds hle_partial
  exact le_trans hvalue_le (hstate k).2

/-- The automaton characterisation of the `a`-coding in the
window: `a ∈ aCodingSet δ ↔ admissible δ a`. -/
theorem mem_aCodingSet_iff_admissible {δ : ℝ} (hδ : δ ∈ window)
    {a : ℕ → ℕ} :
    a ∈ aCodingSet δ ↔ admissible δ a :=
  ⟨admissible_of_mem_aCodingSet hδ, mem_aCodingSet_of_admissible hδ⟩

/-- The state sequence depends only on the digits read so far:
if `a` and `b` agree below `k`, their states agree up to `k`.
This is what makes the first-return time of a word well defined
from the word alone. -/
theorem stateSeq_congr {δ : ℝ} {a b : ℕ → ℕ} {k : ℕ}
    (h : ∀ i < k, a i = b i) :
    stateSeq δ a k = stateSeq δ b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stateSeq_succ, stateSeq_succ,
      ih (fun i hi => h i (lt_trans hi (Nat.lt_succ_self k))),
      h k (Nat.lt_succ_self k)]


/-- The forced digit at step `k` (§2.3): `dₖ = 1` if `sₖ ≥ 1`
(the `R` step), else `dₖ = 0` (the `L` step, used when
`sₖ < δX`; the path stops when `sₖ ∈ [δX, 1)`). -/
noncomputable def forcedDigit (δ : ℝ) (k : ℕ) : ℕ :=
  if 1 ≤ forcedPath δ k then 1 else 0

theorem forcedDigit_le_one (δ : ℝ) (k : ℕ) :
    forcedDigit δ k ≤ 1 := by
  unfold forcedDigit
  split <;> omega

/-- A return to the full state at step `k`: the `L` step is taken
from a state `≥ δX`, so the next state is `X` (§3, "First
returns": "the L-step leads to `[0, β min(b, δX)]`, which is the
full state exactly when `b ≥ δX`"). -/
def returnAt (δ : ℝ) (a : ℕ → ℕ) (k : ℕ) : Prop :=
  a k = 0 ∧ δ * X δ ≤ stateSeq δ a k

/-- After a return, the state is the full state `X`. -/
theorem stateSeq_succ_of_returnAt {δ : ℝ} (hδ : δ ∈ window)
    {a : ℕ → ℕ} {k : ℕ} (hk : returnAt δ a k) :
    stateSeq δ a (k + 1) = X δ := by
  obtain ⟨hδ0, -, -⟩ := window_bounds hδ
  rw [stateSeq_succ]
  unfold stateStep
  rw [if_pos hk.1]
  apply min_eq_left
  rw [le_div_iff₀ hδ0]
  calc X δ * δ = δ * X δ := by ring
    _ ≤ stateSeq δ a k := hk.2

/-- Before the first return, an admissible sequence follows the
forced path exactly: states equal `sⱼ`, digits equal `dⱼ`, and
no state lies in the stopping interval `[δX, 1)` (§3: "A word
from the full state returns to it for the first time after `n`
steps exactly when it follows the forced path for `n - 1`
steps").  Here `k` is any index before which there is no return;
the conclusions hold up to `k`. -/
theorem eq_forcedPath_of_no_return {δ : ℝ} (hδ : δ ∈ window)
    {a : ℕ → ℕ} (ha : admissible δ a) {k : ℕ}
    (hno : ∀ j < k, ¬ returnAt δ a j) :
    stateSeq δ a k = forcedPath δ k
      ∧ (∀ j < k, stateSeq δ a j = forcedPath δ j
          ∧ a j = forcedDigit δ j
          ∧ forcedPath δ j ∉ Set.Ico (δ * X δ) 1) := by
  have hδX1 : δ * X δ < 1 := (window_X_bounds hδ).2.1
  induction k with
  | zero =>
    exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ k ih =>
    have ih' := ih (fun j hj => hno j (lt_trans hj (Nat.lt_succ_self k)))
    have hstatek : stateSeq δ a k = forcedPath δ k := ih'.1
    have hnok : ¬ returnAt δ a k := hno k (Nat.lt_succ_self k)
    have hak01 : a k ≤ 1 := ha.1 k
    -- The digit at `k` is forced, and `sₖ ∉ [δX, 1)`.
    have hdigit : a k = forcedDigit δ k
        ∧ forcedPath δ k ∉ Set.Ico (δ * X δ) 1 := by
      unfold forcedDigit
      by_cases hs : 1 ≤ forcedPath δ k
      · rw [if_pos hs]
        refine ⟨?_, fun hmem => by linarith [hmem.2]⟩
        by_contra hne
        have hak0 : a k = 0 := by omega
        exact hnok ⟨hak0, by
          rw [hstatek]
          linarith [hs, hδX1]⟩
      · rw [if_neg hs]
        have hs1 : forcedPath δ k < 1 := not_le.1 hs
        have hak0 : a k = 0 := by
          by_contra hne
          have hak1 : a k = 1 := by omega
          have := ha.2 k hak1
          rw [hstatek] at this
          linarith
        refine ⟨hak0, ?_⟩
        intro hmem
        exact hnok ⟨hak0, by rw [hstatek]; exact hmem.1⟩
    refine ⟨?_, fun j hj => ?_⟩
    · -- Next state follows the forced path.
      rw [stateSeq_succ, hstatek, hdigit.1]
      unfold stateStep forcedDigit
      by_cases hs : 1 ≤ forcedPath δ k
      · rw [if_pos hs, if_neg (by omega : ¬ (1 : ℕ) = 0)]
        exact (forcedPath_succ_of_ge_one hs).symm
      · rw [if_neg hs, if_pos rfl]
        have hs1 : forcedPath δ k < 1 := not_le.1 hs
        have hslt : forcedPath δ k < δ * X δ := by
          by_contra hge
          exact hdigit.2 ⟨le_of_not_gt hge, hs1⟩
        have hδ0 : 0 < δ := (window_bounds hδ).1
        have hmin : min (X δ) (forcedPath δ k / δ)
            = forcedPath δ k / δ := by
          apply min_eq_right
          rw [div_le_iff₀ hδ0]
          calc forcedPath δ k ≤ δ * X δ := hslt.le
            _ = X δ * δ := by ring
        rw [hmin]
        exact (forcedPath_succ_of_lt_one hs1).symm
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjk | rfl
      · exact ih'.2 j hjk
      · exact ⟨hstatek, hdigit.1, hdigit.2⟩

/-- First return gives a return length: if `a` is admissible, has
no return before `k`, and returns at `k`, then `k + 1 ∈ Aδ`, the
digits before `k` are the forced digits, and `a k = 0`.  This is
the uniqueness half of "there is one first-return word of each
length `n ∈ Aδ` and none of other lengths" (§3). -/
theorem mem_returnSet_of_first_return {δ : ℝ} (hδ : δ ∈ window)
    {a : ℕ → ℕ} (ha : admissible δ a) {k : ℕ}
    (hno : ∀ j < k, ¬ returnAt δ a j) (hk : returnAt δ a k) :
    k + 1 ∈ returnSet δ
      ∧ (∀ j < k, a j = forcedDigit δ j) ∧ a k = 0 := by
  have h := eq_forcedPath_of_no_return hδ ha hno
  refine ⟨⟨k, rfl, ?_, fun j hj => (h.2 j hj).2.2⟩,
    fun j hj => (h.2 j hj).2.1, hk.1⟩
  rw [← h.1]
  exact hk.2

/-- The sequence obtained by a first-return word of length `m`
followed by a sequence `c`: forced digits, then `0` at position
`m - 1`, then `c`. -/
noncomputable def returnThen (δ : ℝ) (m : ℕ) (c : ℕ → ℕ) : ℕ → ℕ :=
  fun i => if i < m - 1 then forcedDigit δ i
    else if i = m - 1 then 0
    else c (i - m)

/-- States along `returnThen` before the return follow the forced
path, for `m ∈ Aδ`. -/
theorem stateSeq_returnThen_of_le {δ : ℝ} (hδ : δ ∈ window)
    {m : ℕ} (hm : m ∈ returnSet δ) (c : ℕ → ℕ) {j : ℕ}
    (hj : j ≤ m - 1) :
    stateSeq δ (returnThen δ m c) j = forcedPath δ j := by
  obtain ⟨k, hk, -, hguard⟩ := hm
  have hmk : m - 1 = k := by omega
  induction j with
  | zero => rfl
  | succ j ih =>
    have hjk : j < k := by omega
    have ih' := ih (by omega)
    rw [stateSeq_succ, ih']
    have hdigit : returnThen δ m c j = forcedDigit δ j := by
      unfold returnThen
      rw [if_pos (by omega)]
    rw [hdigit]
    unfold stateStep forcedDigit
    by_cases hs : 1 ≤ forcedPath δ j
    · rw [if_pos hs, if_neg (by omega : ¬ (1 : ℕ) = 0)]
      exact (forcedPath_succ_of_ge_one hs).symm
    · rw [if_neg hs, if_pos rfl]
      have hs1 : forcedPath δ j < 1 := not_le.1 hs
      have hslt : forcedPath δ j < δ * X δ := by
        by_contra hge
        exact hguard j hjk ⟨le_of_not_gt hge, hs1⟩
      have hδ0 : 0 < δ := (window_bounds hδ).1
      have hmin : min (X δ) (forcedPath δ j / δ)
          = forcedPath δ j / δ := by
        apply min_eq_right
        rw [div_le_iff₀ hδ0]
        calc forcedPath δ j ≤ δ * X δ := hslt.le
          _ = X δ * δ := by ring
      rw [hmin]
      exact (forcedPath_succ_of_lt_one hs1).symm

/-- `returnThen` returns first at step `m - 1`, for `m ∈ Aδ`:
no return before, and a return at `m - 1`.  Hence the first
return time of a concatenated word recovers `m`. -/
theorem returnThen_first_return {δ : ℝ} (hδ : δ ∈ window)
    {m : ℕ} (hm : m ∈ returnSet δ) (c : ℕ → ℕ) :
    (∀ j < m - 1, ¬ returnAt δ (returnThen δ m c) j)
      ∧ returnAt δ (returnThen δ m c) (m - 1) := by
  have hm' := hm
  obtain ⟨k, hk, hge, hguard⟩ := hm
  have hmk : m - 1 = k := by omega
  have hδX1 : δ * X δ < 1 := (window_X_bounds hδ).2.1
  constructor
  · intro j hj hret
    have hstate : stateSeq δ (returnThen δ m c) j
        = forcedPath δ j :=
      stateSeq_returnThen_of_le hδ hm' c hj.le
    have hdigit : returnThen δ m c j = forcedDigit δ j := by
      unfold returnThen
      rw [if_pos hj]
    unfold forcedDigit at hdigit
    by_cases hs : 1 ≤ forcedPath δ j
    · rw [if_pos hs] at hdigit
      have h1 := hret.1
      rw [hdigit] at h1
      omega
    · rw [if_neg hs] at hdigit
      have hs1 : forcedPath δ j < 1 := not_le.1 hs
      have hslt : forcedPath δ j < δ * X δ := by
        by_contra hge'
        exact hguard j (by omega) ⟨le_of_not_gt hge', hs1⟩
      have h2 := hret.2
      rw [hstate] at h2
      linarith
  · constructor
    · unfold returnThen
      rw [if_neg (lt_irrefl _), if_pos rfl]
    · have hstate : stateSeq δ (returnThen δ m c) (m - 1)
          = forcedPath δ (m - 1) :=
        stateSeq_returnThen_of_le hδ hm' c (le_refl _)
      rw [hstate, hmk]
      exact hge

/-- After the return, states along `returnThen` are the states of
the tail sequence `c` from the full state. -/
theorem stateSeq_returnThen_add {δ : ℝ} (hδ : δ ∈ window)
    {m : ℕ} (hm : m ∈ returnSet δ) (c : ℕ → ℕ) (t : ℕ) :
    stateSeq δ (returnThen δ m c) (m + t) = stateSeq δ c t := by
  have hmpos : 1 ≤ m := returnSet_pos hm
  induction t with
  | zero =>
    simp only [add_zero, stateSeq_zero]
    have hret := (returnThen_first_return hδ hm c).2
    have h := stateSeq_succ_of_returnAt hδ hret
    have hidx : m - 1 + 1 = m := by omega
    rw [hidx] at h
    exact h
  | succ t ih =>
    have hidx : m + (t + 1) = (m + t) + 1 := by omega
    rw [hidx, stateSeq_succ, stateSeq_succ, ih]
    congr 1
    unfold returnThen
    rw [if_neg (by omega), if_neg (by omega)]
    congr 1
    omega

/-- Concatenation with a first-return word preserves
admissibility: if `m ∈ Aδ` and `c` is admissible, so is
`returnThen δ m c`.  This is the existence half of the
first-return decomposition (§3). -/
theorem admissible_returnThen {δ : ℝ} (hδ : δ ∈ window)
    {m : ℕ} (hm : m ∈ returnSet δ) {c : ℕ → ℕ}
    (hc : admissible δ c) :
    admissible δ (returnThen δ m c) := by
  have hmpos : 1 ≤ m := returnSet_pos hm
  constructor
  · intro i
    unfold returnThen
    by_cases h1 : i < m - 1
    · rw [if_pos h1]
      exact forcedDigit_le_one δ i
    · rw [if_neg h1]
      by_cases h2 : i = m - 1
      · rw [if_pos h2]
        exact zero_le_one
      · rw [if_neg h2]
        exact hc.1 _
  · intro j hj
    by_cases hjm : j < m
    · by_cases hj1 : j < m - 1
      · have hdigit : returnThen δ m c j = forcedDigit δ j := by
          unfold returnThen
          rw [if_pos hj1]
        rw [hdigit] at hj
        unfold forcedDigit at hj
        by_cases hs : 1 ≤ forcedPath δ j
        · rw [stateSeq_returnThen_of_le hδ hm c hj1.le]
          exact hs
        · rw [if_neg hs] at hj
          omega
      · have hjeq : j = m - 1 := by omega
        subst hjeq
        unfold returnThen at hj
        rw [if_neg (lt_irrefl _), if_pos rfl] at hj
        omega
    · have hjt : j = m + (j - m) := by omega
      have hdigit : returnThen δ m c j = c (j - m) := by
        unfold returnThen
        rw [if_neg (by omega), if_neg (by omega)]
      rw [hdigit] at hj
      have hstate : stateSeq δ (returnThen δ m c) j
          = stateSeq δ c (j - m) := by
        conv_lhs => rw [hjt]
        exact stateSeq_returnThen_add hδ hm c (j - m)
      rw [hstate]
      exact hc.2 _ hj


/-- `a`-words are binary, so there are only finitely many. -/
theorem aWordSet_finite (δ : ℝ) (n : ℕ) : (aWordSet δ n).Finite := by
  refine Set.Finite.subset
    (s := Set.univ.pi (fun _ : Fin n => ({0, 1} : Set ℕ))) ?_ ?_
  · exact Set.Finite.pi (fun _ => Set.toFinite _)
  · intro w hw i _
    obtain ⟨a, ha, hwa⟩ := hw
    have hi : w i ≤ 1 := by rw [hwa i]; exact ha.1 i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

/-- Shifts of `a`-coding sequences stay in the `a`-coding. -/
theorem aCodingSet_shift_add {δ : ℝ} {a : ℕ → ℕ}
    (ha : a ∈ aCodingSet δ) (m : ℕ) :
    (fun i => a (m + i)) ∈ aCodingSet δ := by
  refine ⟨fun i => ha.1 (m + i), fun k => ?_⟩
  have h := ha.2 (m + k)
  have hsum : (∑' i, ((fun i => a (m + i)) (k + i) : ℝ) * δ ^ i)
      = ∑' i, (a (m + k + i) : ℝ) * δ ^ i := by
    apply tsum_congr
    intro i
    have : m + (k + i) = m + k + i := by omega
    simp only []
    rw [this]
  rw [hsum]
  exact h

/-- The suffix of a word after `m` letters. -/
def suffixWord {n m : ℕ} (w : Fin n → ℕ) : Fin (n - m) → ℕ :=
  fun i => w ⟨m + i, by have hi := i.isLt; omega⟩

/-- A first-return word of length `m` followed by a word `u`:
forced digits, then `0`, then `u`. -/
noncomputable def concatReturnWord (δ : ℝ) (n m : ℕ)
    (u : Fin (n - m) → ℕ) : Fin n → ℕ :=
  fun i => if _h1 : (i : ℕ) < m - 1 then forcedDigit δ i
    else if _h2 : (i : ℕ) = m - 1 then 0
    else u ⟨(i : ℕ) - m, by have hi := i.isLt; omega⟩

theorem concatReturnWord_of_lt {δ : ℝ} {n m : ℕ}
    {u : Fin (n - m) → ℕ} {i : Fin n} (hi : (i : ℕ) < m - 1) :
    concatReturnWord δ n m u i = forcedDigit δ i := by
  unfold concatReturnWord
  rw [dif_pos hi]

theorem concatReturnWord_of_eq {δ : ℝ} {n m : ℕ}
    {u : Fin (n - m) → ℕ} {i : Fin n} (hi : (i : ℕ) = m - 1) :
    concatReturnWord δ n m u i = 0 := by
  unfold concatReturnWord
  rw [dif_neg (by omega), dif_pos hi]

theorem concatReturnWord_of_ge {δ : ℝ} {n m : ℕ} (hm : 1 ≤ m)
    {u : Fin (n - m) → ℕ} {i : Fin n} (hi : m ≤ (i : ℕ)) :
    concatReturnWord δ n m u i
      = u ⟨(i : ℕ) - m, by have _hi' := i.isLt; omega⟩ := by
  unfold concatReturnWord
  rw [dif_neg (by omega), dif_neg (by omega)]

/-- `returnAt` depends only on digits up to `k`. -/
theorem returnAt_congr {δ : ℝ} {a b : ℕ → ℕ} {k : ℕ}
    (h : ∀ i ≤ k, a i = b i) :
    returnAt δ a k ↔ returnAt δ b k := by
  unfold returnAt
  rw [h k (le_refl k),
    stateSeq_congr (fun i hi => h i hi.le)]

/-- Digits of a word before its first return are forced. -/
theorem digit_eq_forced_of_no_return {δ : ℝ} (hδ : δ ∈ window)
    {n : ℕ} {w : Fin n → ℕ} (hw : w ∈ aWordSet δ n)
    {k : ℕ} (hk : k ≤ n)
    (hno : ∀ j < k, ¬ returnAt δ (extendZero w) j)
    {j : ℕ} (hj : j < k) :
    w ⟨j, lt_of_lt_of_le hj hk⟩ = forcedDigit δ j := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  have hext : extendZero w ∈ aCodingSet δ :=
    ((mem_aWordSet_iff_extendZero hδ0.le hδ1).1 hw).2
  have hadm : admissible δ (extendZero w) :=
    admissible_of_mem_aCodingSet hδ hext
  have h := (eq_forcedPath_of_no_return hδ hadm hno).2 j hj
  have hdigit : extendZero w j = forcedDigit δ j := h.2.1
  unfold extendZero at hdigit
  rw [dif_pos (lt_of_lt_of_le hj hk)] at hdigit
  exact hdigit

/-- The suffix of an `a`-word is an `a`-word. -/
theorem suffixWord_mem_aWordSet {δ : ℝ} {n m : ℕ} (hm : m ≤ n)
    {w : Fin n → ℕ} (hw : w ∈ aWordSet δ n) :
    suffixWord w ∈ aWordSet δ (n - m) := by
  obtain ⟨a, ha, hwa⟩ := hw
  refine ⟨fun i => a (m + i), aCodingSet_shift_add ha m, fun i => ?_⟩
  unfold suffixWord
  simp only []
  exact hwa ⟨m + i, by have hi := i.isLt; omega⟩

/-- Concatenating a first-return word with an `a`-word gives an
`a`-word (§3: every word splits into first-return words and a
forced prefix; conversely such concatenations are words). -/
theorem concatReturnWord_mem_aWordSet {δ : ℝ} (hδ : δ ∈ window)
    {n m : ℕ} (hm : m ∈ returnSet δ) (hmn : m ≤ n)
    {u : Fin (n - m) → ℕ} (hu : u ∈ aWordSet δ (n - m)) :
    concatReturnWord δ n m u ∈ aWordSet δ n := by
  obtain ⟨c, hc, huc⟩ := hu
  have hadm : admissible δ c := admissible_of_mem_aCodingSet hδ hc
  have hseq : returnThen δ m c ∈ aCodingSet δ :=
    mem_aCodingSet_of_admissible hδ (admissible_returnThen hδ hm hadm)
  refine ⟨returnThen δ m c, hseq, fun i => ?_⟩
  by_cases h1 : (i : ℕ) < m - 1
  · rw [concatReturnWord_of_lt h1]
    unfold returnThen
    rw [if_pos h1]
  · by_cases h2 : (i : ℕ) = m - 1
    · rw [concatReturnWord_of_eq h2]
      unfold returnThen
      rw [if_neg h1, if_pos h2]
    · have hge : m ≤ (i : ℕ) := by
        have hmpos : 1 ≤ m := returnSet_pos hm
        omega
      rw [concatReturnWord_of_ge (returnSet_pos hm) hge]
      unfold returnThen
      rw [if_neg h1, if_neg h2]
      exact huc ⟨(i : ℕ) - m, by have hi := i.isLt; omega⟩

/-- Concatenation with a fixed first-return word is injective
(the suffix is recovered from positions `≥ m`). -/
theorem concatReturnWord_injective {δ : ℝ} {n m : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    Function.Injective (concatReturnWord δ n m) := by
  intro u u' h
  funext i
  have hi : m + (i : ℕ) < n := by
    have := i.isLt
    omega
  have h1 := congrFun h ⟨m + i, hi⟩
  have e1 := concatReturnWord_of_ge (δ := δ) (n := n) (m := m) hm
    (u := u) (i := ⟨m + i, hi⟩) (by show m ≤ m + (i : ℕ); omega)
  have e2 := concatReturnWord_of_ge (δ := δ) (n := n) (m := m) hm
    (u := u') (i := ⟨m + i, hi⟩) (by show m ≤ m + (i : ℕ); omega)
  rw [e1, e2] at h1
  have hidx : m + (i : ℕ) - m = (i : ℕ) := by omega
  simp only [hidx] at h1
  exact h1

/-- Digits of `returnThen δ m c` agree with the concatenated word
below `n`, when `c` realises `u`. -/
theorem returnThen_eq_concatReturnWord {δ : ℝ} {n m : ℕ} (hm : 1 ≤ m)
    {c : ℕ → ℕ} {u : Fin (n - m) → ℕ}
    (huc : ∀ i : Fin (n - m), u i = c i)
    {i : ℕ} (hi : i < n) :
    returnThen δ m c i = concatReturnWord δ n m u ⟨i, hi⟩ := by
  by_cases h1 : i < m - 1
  · unfold returnThen
    rw [if_pos h1, concatReturnWord_of_lt h1]
  · by_cases h2 : i = m - 1
    · unfold returnThen
      rw [if_neg h1, if_pos h2, concatReturnWord_of_eq h2]
    · have hge : m ≤ i := by omega
      unfold returnThen
      rw [if_neg h1, if_neg h2, concatReturnWord_of_ge hm hge]
      exact (huc ⟨i - m, by omega⟩).symm


/-- Counting bound for a finite union of sets. -/
theorem ncard_biUnion_finset_le {ι α : Type*} (s : Finset ι)
    (t : ι → Set α) :
    (⋃ i ∈ (s : Set ι), t i).ncard ≤ ∑ i ∈ s, (t i).ncard := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.coe_insert, Set.biUnion_insert]
    exact le_trans (Set.ncard_union_le _ _)
      (Nat.add_le_add_left ih _)

/-- Counting equality for a finite pairwise disjoint union. -/
theorem sum_ncard_eq_ncard_biUnion_finset {ι α : Type*}
    (s : Finset ι) (t : ι → Set α)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (t i) (t j))
    (hfin : ∀ i ∈ s, (t i).Finite) :
    (∑ i ∈ s, (t i).ncard) = (⋃ i ∈ (s : Set ι), t i).ncard := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    have ih' := ih (fun i hi j hj hij =>
      hdisj i (Finset.mem_insert_of_mem hi) j
        (Finset.mem_insert_of_mem hj) hij)
      (fun i hi => hfin i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert has, ih', Finset.coe_insert,
      Set.biUnion_insert,
      Set.ncard_union_eq _ (hfin a (Finset.mem_insert_self a s))
        (Set.Finite.biUnion (Finset.finite_toSet s)
          (fun i hi => hfin i (Finset.mem_insert_of_mem
            (Finset.mem_coe.1 hi))))]
    apply Set.disjoint_left.2
    intro w hw1 hw2
    obtain ⟨i, hi, hwi⟩ := Set.mem_iUnion₂.1 hw2
    have hi' : i ∈ s := Finset.mem_coe.1 hi
    have hne : a ≠ i := fun h => has (h ▸ hi')
    exact Set.disjoint_left.1
      (hdisj a (Finset.mem_insert_self a s) i
        (Finset.mem_insert_of_mem hi') hne) hw1 hwi

/-- Words of length `n` whose first return is at step `m - 1`
(so the first-return word has length `m`). -/
def firstReturnWordSet (δ : ℝ) (n m : ℕ) : Set (Fin n → ℕ) :=
  {w ∈ aWordSet δ n | returnAt δ (extendZero w) (m - 1)
    ∧ ∀ j < m - 1, ¬ returnAt δ (extendZero w) j}

/-- Words with a given first-return length `m ≤ n` are counted
by their suffixes: at most `N_{n-m}` of them, since the prefix
is the unique first-return word of length `m`. -/
theorem firstReturnWordSet_ncard_le {δ : ℝ} (hδ : δ ∈ window)
    {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (firstReturnWordSet δ n m).ncard ≤ wordCount δ (n - m) := by
  rw [← aWordSet_ncard hδ (n - m)]
  refine Set.ncard_le_ncard_of_injOn suffixWord ?_ ?_
    (aWordSet_finite δ (n - m))
  · intro w hw
    exact suffixWord_mem_aWordSet hmn hw.1
  · intro w hw w' hw' h
    funext i
    by_cases h1 : (i : ℕ) < m - 1
    · have e1 := digit_eq_forced_of_no_return hδ hw.1 (by omega) hw.2.2 h1
      have e2 := digit_eq_forced_of_no_return hδ hw'.1 (by omega) hw'.2.2 h1
      rw [show i = ⟨(i : ℕ), i.isLt⟩ from rfl] at *
      rw [e1, e2]
    · by_cases h2 : (i : ℕ) = m - 1
      · have e1 : w i = 0 := by
          have hr := hw.2.1.1
          unfold extendZero at hr
          rw [dif_pos (by omega : m - 1 < n)] at hr
          simpa [← h2] using hr
        have e2 : w' i = 0 := by
          have hr := hw'.2.1.1
          unfold extendZero at hr
          rw [dif_pos (by omega : m - 1 < n)] at hr
          simpa [← h2] using hr
        rw [e1, e2]
      · have hge : m ≤ (i : ℕ) := by omega
        have h1 := congrFun h ⟨(i : ℕ) - m, by
          have hi := i.isLt; omega⟩
        unfold suffixWord at h1
        simp only [] at h1
        have hidx : m + ((i : ℕ) - m) = (i : ℕ) := by omega
        simpa [hidx] using h1

/-- Upper counting recurrence from the first-return
decomposition: every word either never returns (the forced
prefix, one word) or has a first return of some length
`m ∈ Aδ`, `m ≤ n`, followed by an arbitrary word of length
`n - m`.  Hence `Nn ≤ 1 + ∑_{m ∈ Aδ, m ≤ n} N_{n-m}`. -/
theorem wordCount_le_one_add_sum {δ : ℝ} (hδ : δ ∈ window)
    (n : ℕ) :
    wordCount δ n ≤ 1
      + ∑ m ∈ (Finset.range (n + 1)).filter (· ∈ returnSet δ),
          wordCount δ (n - m) := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  rw [← aWordSet_ncard hδ n]
  set s : Finset ℕ :=
    (Finset.range (n + 1)).filter (· ∈ returnSet δ) with hs
  have hsubset : aWordSet δ n
      ⊆ {fun i : Fin n => forcedDigit δ i}
        ∪ ⋃ m ∈ (s : Set ℕ), firstReturnWordSet δ n m := by
    intro w hw
    by_cases hex : ∃ k, k < n ∧ returnAt δ (extendZero w) k
    · right
      set k := Nat.find hex with hk
      obtain ⟨hkn, hkret⟩ := Nat.find_spec hex
      have hno : ∀ j < k, ¬ returnAt δ (extendZero w) j := by
        intro j hj hret
        have hjk : k ≤ j := Nat.find_min' hex ⟨lt_trans hj hkn, hret⟩
        omega
      have hext : extendZero w ∈ aCodingSet δ :=
        ((mem_aWordSet_iff_extendZero hδ0.le hδ1).1 hw).2
      have hadm : admissible δ (extendZero w) :=
        admissible_of_mem_aCodingSet hδ hext
      have hmA : k + 1 ∈ returnSet δ :=
        (mem_returnSet_of_first_return hδ hadm hno hkret).1
      apply Set.mem_biUnion (x := k + 1)
      · apply Finset.mem_coe.2
        rw [hs, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hmA⟩
      · refine ⟨hw, ?_, ?_⟩
        · have hidx : k + 1 - 1 = k := by omega
          rw [hidx]
          exact hkret
        · have hidx : k + 1 - 1 = k := by omega
          rw [hidx]
          exact hno
    · left
      have hno : ∀ j < n, ¬ returnAt δ (extendZero w) j := by
        intro j hj hret
        exact hex ⟨j, hj, hret⟩
      simp only [Set.mem_singleton_iff]
      funext i
      exact digit_eq_forced_of_no_return hδ hw (le_refl n) hno i.isLt
  have hfin : ({fun i : Fin n => forcedDigit δ i}
      ∪ ⋃ m ∈ (s : Set ℕ), firstReturnWordSet δ n m).Finite := by
    apply Set.Finite.union (Set.finite_singleton _)
    apply Set.Finite.biUnion (Finset.finite_toSet s)
    intro m _
    exact Set.Finite.subset (aWordSet_finite δ n)
      (fun w hw => hw.1)
  calc (aWordSet δ n).ncard
      ≤ ({fun i : Fin n => forcedDigit δ i}
          ∪ ⋃ m ∈ (s : Set ℕ), firstReturnWordSet δ n m).ncard :=
        Set.ncard_le_ncard hsubset hfin
    _ ≤ 1 + ∑ m ∈ s, wordCount δ (n - m) := by
        refine le_trans (Set.ncard_union_le _ _) ?_
        rw [Set.ncard_singleton]
        apply Nat.add_le_add_left
        refine le_trans (ncard_biUnion_finset_le s _) ?_
        apply Finset.sum_le_sum
        intro m hm
        rw [hs, Finset.mem_filter, Finset.mem_range] at hm
        exact firstReturnWordSet_ncard_le hδ
          (returnSet_pos hm.2) (by omega)

/-- Lower counting recurrence: for any finite `F ⊆ Aδ` with all
lengths `≤ n`, concatenating first-return words of lengths in
`F` with arbitrary suffixes gives distinct words of length
`n` (the first-return time recovers the length), so
`∑_{m ∈ F} N_{n-m} ≤ Nn`. -/
theorem sum_wordCount_le {δ : ℝ} (hδ : δ ∈ window)
    (n : ℕ) {F : Finset ℕ}
    (hF : ∀ m ∈ F, m ∈ returnSet δ)
    (hFn : ∀ m ∈ F, m ≤ n) :
    (∑ m ∈ F, wordCount δ (n - m)) ≤ wordCount δ n := by
  rw [← aWordSet_ncard hδ n]
  have himage_ncard : ∀ m ∈ F,
      (concatReturnWord δ n m '' aWordSet δ (n - m)).ncard
        = wordCount δ (n - m) := by
    intro m hm
    rw [Set.InjOn.ncard_image (by intro u _ u' _ h; exact concatReturnWord_injective (returnSet_pos (hF m hm)) (hFn m hm) h)]
    exact aWordSet_ncard hδ (n - m)
  have hdisj : ∀ m ∈ F, ∀ m' ∈ F, m ≠ m' →
      Disjoint (concatReturnWord δ n m '' aWordSet δ (n - m))
        (concatReturnWord δ n m' '' aWordSet δ (n - m')) := by
    intro m hm m' hm' hne
    rw [Set.disjoint_left]
    rintro w ⟨u, hu, rfl⟩ ⟨u', hu', hEq⟩
    obtain ⟨c, hc, huc⟩ := hu
    obtain ⟨c', hc', huc'⟩ := hu'
    have hagree : ∀ i < n,
        returnThen δ m c i = returnThen δ m' c' i := by
      intro i hi
      rw [returnThen_eq_concatReturnWord (returnSet_pos (hF m hm))
          huc hi,
        returnThen_eq_concatReturnWord (returnSet_pos (hF m' hm'))
          huc' hi, hEq]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hret := (returnThen_first_return hδ (hF m hm) c).2
      have hno := (returnThen_first_return hδ (hF m' hm') c').1
        (m - 1) (by
          have := returnSet_pos (hF m hm)
          omega)
      exact hno ((returnAt_congr (fun i hi => hagree i (by
        have hmpos := returnSet_pos (hF m hm)
        have hmn := hFn m hm
        omega))).1 hret)
    · have hret := (returnThen_first_return hδ (hF m' hm') c').2
      have hno := (returnThen_first_return hδ (hF m hm) c).1
        (m' - 1) (by
          have := returnSet_pos (hF m' hm')
          omega)
      exact hno ((returnAt_congr (fun i hi =>
        (hagree i (by
          have hmpos := returnSet_pos (hF m' hm')
          have hmn := hFn m' hm'
          omega)).symm)).1 hret)
  have hsubset : (⋃ m ∈ (F : Set ℕ),
        concatReturnWord δ n m '' aWordSet δ (n - m))
      ⊆ aWordSet δ n := by
    intro w hw
    obtain ⟨m, hm, u, hu, rfl⟩ := Set.mem_iUnion₂.1 hw
    exact concatReturnWord_mem_aWordSet hδ (hF m (Finset.mem_coe.1 hm))
      (hFn m (Finset.mem_coe.1 hm)) hu
  calc (∑ m ∈ F, wordCount δ (n - m))
      = ∑ m ∈ F, (concatReturnWord δ n m
          '' aWordSet δ (n - m)).ncard :=
        Finset.sum_congr rfl (fun m hm => (himage_ncard m hm).symm)
    _ = (⋃ m ∈ (F : Set ℕ), concatReturnWord δ n m
          '' aWordSet δ (n - m)).ncard :=
        sum_ncard_eq_ncard_biUnion_finset F _ hdisj
          (fun m _ => Set.Finite.image _ (aWordSet_finite δ _))
    _ ≤ (aWordSet δ n).ncard :=
        Set.ncard_le_ncard hsubset (aWordSet_finite δ n)


/-- `Gδ(z) < 1` for `0 ≤ z < z*(δ)` in the window, from the
lower Lipschitz bound `G_sub_ge` and `Gδ(z*) = 1`. -/
theorem G_lt_one_of_lt_zStar {δ z : ℝ} (hδ : δ ∈ window)
    (hz0 : 0 ≤ z) (hz : z < zStar δ) :
    G δ z < 1 := by
  obtain ⟨hzstar, hG⟩ := zStar_spec hδ
  have h := G_sub_ge hδ hz0 hz.le hzstar.2
  rw [hG] at h
  linarith

/-- `Gδ(z) > 1` for `z*(δ) < z < 1` in the window. -/
theorem one_lt_G_of_zStar_lt {δ z : ℝ} (hδ : δ ∈ window)
    (hz : zStar δ < z) (hz1 : z < 1) :
    1 < G δ z := by
  obtain ⟨hzstar, hG⟩ := zStar_spec hδ
  have h := G_sub_ge hδ hzstar.1.le hz.le hz1
  rw [hG] at h
  linarith

/-- Finite partial sums of `Gδ(z)` over return lengths `≤ n`
are at most `Gδ(z)`, for `0 ≤ z < 1`. -/
theorem sum_pow_returnSet_le_G {δ z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) (n : ℕ) :
    (∑ m ∈ (Finset.range (n + 1)).filter (· ∈ returnSet δ), z ^ m)
      ≤ G δ z := by
  have hsumm : Summable
      (fun k : ℕ => if k + 1 ∈ returnSet δ then z ^ (k + 1) else 0) := by
    apply summable_of_norm_bounded (fun k : ℕ => z ^ (k + 1))
    · exact (summable_geometric_of_lt_one hz0 hz1).mul_left z
        |>.congr (fun k => by rw [pow_succ'])
    · intro k
      by_cases hk : k + 1 ∈ returnSet δ
      · rw [if_pos hk, Real.norm_eq_abs, abs_pow, abs_of_nonneg hz0]
      · rw [if_neg hk, norm_zero]
        exact pow_nonneg hz0 _
  rw [G_eq_tsum_indicator hz0 hz1]
  have hsum_eq : (∑ m ∈ (Finset.range (n + 1)).filter
        (· ∈ returnSet δ), z ^ m)
      = ∑ k ∈ Finset.range n,
          (if k + 1 ∈ returnSet δ then z ^ (k + 1) else 0) := by
    rw [Finset.sum_filter]
    rw [Finset.sum_range_succ']
    have h0 : (if (0 : ℕ) ∈ returnSet δ then z ^ 0 else 0) = 0 := by
      rw [if_neg]
      rintro ⟨k, hk, -, -⟩
      omega
    rw [h0, add_zero]
  rw [hsum_eq]
  exact Summable.sum_le_tsum _ (fun k _ => by
    by_cases hk : k + 1 ∈ returnSet δ
    · rw [if_pos hk]; exact pow_nonneg hz0 _
    · rw [if_neg hk]) hsumm

/-- Weighted word-count bound from the upper recurrence: for
`0 < z < z*(δ)`, `Nn zⁿ` is bounded by `1/(1 - Gδ(z))`.
Induction on `n` using `Nn ≤ 1 + ∑_{m ∈ Aδ, m ≤ n} N_{n-m}`
and `∑_{m ∈ Aδ, m ≤ n} zᵐ ≤ Gδ(z) < 1`. -/
theorem wordCount_mul_pow_le {δ z : ℝ} (hδ : δ ∈ window)
    (hz0 : 0 < z) (hz : z < zStar δ) (n : ℕ) :
    (wordCount δ n : ℝ) * z ^ n ≤ 1 / (1 - G δ z) := by
  have hG : G δ z < 1 := G_lt_one_of_lt_zStar hδ hz0.le hz
  have hz1 : z < 1 := lt_trans hz (zStar_spec hδ).1.2
  set C : ℝ := 1 / (1 - G δ z) with hC
  have hCpos : 0 < C := by
    rw [hC]
    exact div_pos one_pos (by linarith)
  have hCeq : 1 + C * G δ z = C := by
    have hne : (1 : ℝ) - G δ z ≠ 0 := by linarith
    rw [hC]
    field_simp
    ring
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hrec := wordCount_le_one_add_sum hδ n
    have hrecR : (wordCount δ n : ℝ)
        ≤ 1 + ∑ m ∈ (Finset.range (n + 1)).filter
            (· ∈ returnSet δ), (wordCount δ (n - m) : ℝ) := by
      exact_mod_cast hrec
    have hmul := mul_le_mul_of_nonneg_right hrecR
      (pow_nonneg hz0.le n)
    refine le_trans hmul ?_
    rw [add_mul, one_mul]
    have hzn : z ^ n ≤ 1 :=
      pow_le_one₀ hz0.le hz1.le
    have hsum_le : (∑ m ∈ (Finset.range (n + 1)).filter
          (· ∈ returnSet δ), (wordCount δ (n - m) : ℝ)) * z ^ n
        ≤ C * G δ z := by
      rw [Finset.sum_mul]
      calc (∑ m ∈ (Finset.range (n + 1)).filter
              (· ∈ returnSet δ),
            (wordCount δ (n - m) : ℝ) * z ^ n)
          ≤ ∑ m ∈ (Finset.range (n + 1)).filter
              (· ∈ returnSet δ), C * z ^ m := by
            apply Finset.sum_le_sum
            intro m hm
            rw [Finset.mem_filter, Finset.mem_range] at hm
            have hmpos : 1 ≤ m := returnSet_pos hm.2
            have hih := ih (n - m) (by omega)
            have hsplit : z ^ n = z ^ m * z ^ (n - m) := by
              rw [← pow_add]
              congr 1
              omega
            calc (wordCount δ (n - m) : ℝ) * z ^ n
                = ((wordCount δ (n - m) : ℝ) * z ^ (n - m))
                    * z ^ m := by
                  rw [hsplit]
                  ring
              _ ≤ C * z ^ m :=
                  mul_le_mul_of_nonneg_right hih
                    (pow_nonneg hz0.le m)
        _ = C * ∑ m ∈ (Finset.range (n + 1)).filter
              (· ∈ returnSet δ), z ^ m := by
            rw [Finset.mul_sum]
        _ ≤ C * G δ z :=
            mul_le_mul_of_nonneg_left
              (sum_pow_returnSet_le_G hz0.le hz1 n) hCpos.le
    linarith [hzn, hsum_le, hCeq]

/-- Upper bound for the entropy: `entropy δ ≤ -log z` for every
`0 < z < z*(δ)`, from the weighted word-count bound. -/
theorem entropy_le_neg_log_of_lt_zStar {δ z : ℝ}
    (hδ : δ ∈ window) (hz0 : 0 < z) (hz : z < zStar δ) :
    entropy δ ≤ -Real.log z := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  have hhalf : 1 / 2 ≤ δ := (half_lt_of_mem_window hδ).le
  have hG : G δ z < 1 := G_lt_one_of_lt_zStar hδ hz0.le hz
  set C : ℝ := 1 / (1 - G δ z) with hC
  have hCpos : 0 < C := by
    rw [hC]
    exact div_pos one_pos (by linarith)
  have hbound : ∀ n : ℕ, 1 ≤ n →
      Real.log (wordCount δ n) / n
        ≤ Real.log C / n - Real.log z := by
    intro n hn
    have hNpos : (0 : ℝ) < wordCount δ n := by
      exact_mod_cast wordCount_pos hhalf hδ1 n
    have hle := wordCount_mul_pow_le hδ hz0 hz n
    have hNle : (wordCount δ n : ℝ) ≤ C / z ^ n := by
      rw [le_div_iff₀ (pow_pos hz0 n)]
      exact hle
    have hlog : Real.log (wordCount δ n)
        ≤ Real.log C - n * Real.log z := by
      calc Real.log (wordCount δ n)
          ≤ Real.log (C / z ^ n) :=
            Real.log_le_log hNpos hNle
        _ = Real.log C - n * Real.log z := by
            rw [Real.log_div hCpos.ne' (pow_ne_zero n hz0.ne'),
              Real.log_pow]
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hnR]
    calc Real.log (wordCount δ n)
        ≤ Real.log C - n * Real.log z := hlog
      _ = (Real.log C / n - Real.log z) * n := by
          field_simp
  have htendsto := tendsto_log_wordCount_div hhalf hδ1
  have htendsto2 : Tendsto
      (fun n : ℕ => Real.log C / n - Real.log z) atTop
      (𝓝 (-Real.log z)) := by
    have h1 : Tendsto (fun n : ℕ => Real.log C / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 := h1.sub (tendsto_const_nhds (x := Real.log z))
    simpa using h2
  refine le_of_tendsto_of_tendsto htendsto htendsto2 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact hbound n hn


/-- If `Gδ(z) > 1`, some finite set of return lengths already
has `∑_{m ∈ F} zᵐ > 1` (partial sums of the indicator series). -/
theorem exists_finset_sum_pow_gt_one {δ z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) (hG : 1 < G δ z) :
    ∃ F : Finset ℕ, (∀ m ∈ F, m ∈ returnSet δ)
      ∧ 1 < ∑ m ∈ F, z ^ m := by
  have hsumm : Summable
      (fun k : ℕ => if k + 1 ∈ returnSet δ then z ^ (k + 1) else 0) := by
    apply summable_of_norm_bounded (fun k : ℕ => z ^ (k + 1))
    · exact (summable_geometric_of_lt_one hz0 hz1).mul_left z
        |>.congr (fun k => by rw [pow_succ'])
    · intro k
      by_cases hk : k + 1 ∈ returnSet δ
      · rw [if_pos hk, Real.norm_eq_abs, abs_pow, abs_of_nonneg hz0]
      · rw [if_neg hk, norm_zero]
        exact pow_nonneg hz0 _
  have htendsto := hsumm.hasSum.tendsto_sum_nat
  rw [← G_eq_tsum_indicator hz0 hz1] at htendsto
  have hev : ∀ᶠ N in atTop,
      1 < ∑ k ∈ Finset.range N,
        (if k + 1 ∈ returnSet δ then z ^ (k + 1) else 0) :=
    htendsto.eventually (Ioi_mem_nhds hG)
  obtain ⟨N, hN⟩ := hev.exists
  refine ⟨(Finset.range (N + 1)).filter (· ∈ returnSet δ),
    fun m hm => (Finset.mem_filter.1 hm).2, ?_⟩
  have hsum_eq : (∑ m ∈ (Finset.range (N + 1)).filter
        (· ∈ returnSet δ), z ^ m)
      = ∑ k ∈ Finset.range N,
          (if k + 1 ∈ returnSet δ then z ^ (k + 1) else 0) := by
    rw [Finset.sum_filter, Finset.sum_range_succ']
    have h0 : (if (0 : ℕ) ∈ returnSet δ then z ^ 0 else 0) = 0 := by
      rw [if_neg]
      rintro ⟨k, hk, -, -⟩
      omega
    rw [h0, add_zero]
  rw [hsum_eq]
  exact hN

/-- Exponential lower bound from the lower recurrence: if a
finite set `F` of return lengths satisfies
`∑_{m ∈ F} (z/λ)ᵐ ≥ 1` with `λ > 1`, then
`Nn zⁿ ≥ c λⁿ` for some `c > 0` and all `n`.  Strong induction:
for `n ≥ max F`, `Nn ≥ ∑_{m ∈ F} N_{n-m}`. -/
theorem exists_le_wordCount_mul_pow {δ z lam : ℝ}
    (hδ : δ ∈ window) (hz0 : 0 < z) (hlam : 1 < lam)
    {F : Finset ℕ} (hF : ∀ m ∈ F, m ∈ returnSet δ)
    (hsum : 1 ≤ ∑ m ∈ F, (z / lam) ^ m) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      c * lam ^ n ≤ (wordCount δ n : ℝ) * z ^ n := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  have hhalf : 1 / 2 ≤ δ := (half_lt_of_mem_window hδ).le
  have hFne : F.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne] at hsum
    simp only [Finset.sum_empty] at hsum
    linarith
  set M : ℕ := F.max' hFne with hM
  have hMmem : M ∈ F := Finset.max'_mem F hFne
  have hMpos : 1 ≤ M := returnSet_pos (hF M hMmem)
  have hMle : ∀ m ∈ F, m ≤ M := fun m hm => Finset.le_max' F m hm
  -- `c` is the minimum of `Nn zⁿ / λⁿ` over `n < M`.
  obtain ⟨n₀, hn₀, hn₀min⟩ := Finset.exists_min_image
    (Finset.range M)
    (fun n => (wordCount δ n : ℝ) * z ^ n / lam ^ n)
    ⟨0, Finset.mem_range.2 hMpos⟩
  set c : ℝ := (wordCount δ n₀ : ℝ) * z ^ n₀ / lam ^ n₀ with hc
  have hcpos : 0 < c := by
    rw [hc]
    apply div_pos _ (pow_pos (by linarith) n₀)
    apply mul_pos _ (pow_pos hz0 n₀)
    exact_mod_cast wordCount_pos hhalf hδ1 n₀
  refine ⟨c, hcpos, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hnM : n < M
    · have hle := hn₀min n (Finset.mem_range.2 hnM)
      rw [hc] at *
      rw [le_div_iff₀ (pow_pos (by linarith : (0:ℝ) < lam) n)] at hle
      calc c * lam ^ n
          = ((wordCount δ n₀ : ℝ) * z ^ n₀ / lam ^ n₀) * lam ^ n := rfl
        _ ≤ (wordCount δ n : ℝ) * z ^ n := hle
    · have hnM' : M ≤ n := le_of_not_gt hnM
      have hrec := sum_wordCount_le hδ n hF
        (fun m hm => le_trans (hMle m hm) hnM')
      have hrecR : (∑ m ∈ F, (wordCount δ (n - m) : ℝ))
          ≤ (wordCount δ n : ℝ) := by
        exact_mod_cast hrec
      have hmul := mul_le_mul_of_nonneg_right hrecR
        (pow_nonneg hz0.le n)
      refine le_trans ?_ hmul
      rw [Finset.sum_mul]
      calc c * lam ^ n
          ≤ c * lam ^ n * ∑ m ∈ F, (z / lam) ^ m := by
            have hpos : 0 ≤ c * lam ^ n :=
              mul_nonneg hcpos.le (pow_nonneg (by linarith) n)
            calc c * lam ^ n = c * lam ^ n * 1 := by ring
              _ ≤ c * lam ^ n * ∑ m ∈ F, (z / lam) ^ m :=
                  mul_le_mul_of_nonneg_left hsum hpos
        _ = ∑ m ∈ F, c * lam ^ n * (z / lam) ^ m := by
            rw [Finset.mul_sum]
        _ ≤ ∑ m ∈ F, (wordCount δ (n - m) : ℝ) * z ^ n := by
            apply Finset.sum_le_sum
            intro m hm
            have hmle : m ≤ n := le_trans (hMle m hm) hnM'
            have hmpos : 1 ≤ m := returnSet_pos (hF m hm)
            have hih := ih (n - m) (by omega)
            have hterm : c * lam ^ n * (z / lam) ^ m
                = (c * lam ^ (n - m)) * z ^ m := by
              rw [div_pow]
              have hlamne : lam ≠ 0 := by linarith
              field_simp
              rw [show n = (n - m) + m by omega, pow_add,
                show n - m + m - m = n - m by omega]
              ring
            rw [hterm]
            calc (c * lam ^ (n - m)) * z ^ m
                ≤ ((wordCount δ (n - m) : ℝ) * z ^ (n - m))
                    * z ^ m :=
                  mul_le_mul_of_nonneg_right hih
                    (pow_nonneg hz0.le m)
              _ = (wordCount δ (n - m) : ℝ) * z ^ n := by
                  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hmle]

/-- Lower bound for the entropy: `-log z < entropy δ` for every
`z*(δ) < z < 1`.  Choose finite `F ⊆ Aδ` with
`∑_{m ∈ F} zᵐ > 1`, then `λ > 1` close to `1` with
`∑_{m ∈ F} (z/λ)ᵐ ≥ 1` by continuity; the exponential lower
bound gives `entropy δ ≥ -log z + log λ > -log z`. -/
theorem neg_log_lt_entropy_of_zStar_lt {δ z : ℝ}
    (hδ : δ ∈ window) (hz : zStar δ < z) (hz1 : z < 1) :
    -Real.log z < entropy δ := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  have hhalf : 1 / 2 ≤ δ := (half_lt_of_mem_window hδ).le
  have hz0 : 0 < z := lt_trans (zStar_spec hδ).1.1 hz
  have hG : 1 < G δ z := one_lt_G_of_zStar_lt hδ hz hz1
  obtain ⟨F, hF, hFsum⟩ :=
    exists_finset_sum_pow_gt_one hz0.le hz1 hG
  -- Choose `λ > 1` with `∑_{m ∈ F} (z/λ)ᵐ > 1`.
  have hcont : ContinuousAt
      (fun lam : ℝ => ∑ m ∈ F, (z / lam) ^ m) 1 := by
    apply tendsto_finset_sum
    intro m _
    apply ContinuousAt.pow
    exact continuousAt_const.div continuousAt_id one_ne_zero
  have hev : ∀ᶠ lam in 𝓝[>] (1 : ℝ),
      1 < ∑ m ∈ F, (z / lam) ^ m := by
    apply eventually_nhdsWithin_of_eventually_nhds
    apply hcont.eventually
    exact Ioi_mem_nhds (by simpa using hFsum)
  have hev2 : ∀ᶠ lam in 𝓝[>] (1 : ℝ), (1 : ℝ) < lam :=
    eventually_nhdsWithin_of_forall (fun lam hlam => hlam)
  obtain ⟨lam, hlam_sum, hlam⟩ := (hev.and hev2).exists
  obtain ⟨c, hcpos, hcbound⟩ := exists_le_wordCount_mul_pow
    hδ hz0 hlam hF hlam_sum.le
  have hbound : ∀ n : ℕ, 1 ≤ n →
      Real.log c / n - Real.log z + Real.log lam
        ≤ Real.log (wordCount δ n) / n := by
    intro n hn
    have hNpos : (0 : ℝ) < wordCount δ n := by
      exact_mod_cast wordCount_pos hhalf hδ1 n
    have hle := hcbound n
    have hNge : c * (lam / z) ^ n ≤ (wordCount δ n : ℝ) := by
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hz0 n)]
      exact hle
    have hlog : Real.log c + n * (Real.log lam - Real.log z)
        ≤ Real.log (wordCount δ n) := by
      calc Real.log c + n * (Real.log lam - Real.log z)
          = Real.log (c * (lam / z) ^ n) := by
            rw [Real.log_mul hcpos.ne'
              (pow_ne_zero n (div_ne_zero (by linarith) hz0.ne')),
              Real.log_pow, Real.log_div (by linarith) hz0.ne']
        _ ≤ Real.log (wordCount δ n) :=
            Real.log_le_log
              (mul_pos hcpos (pow_pos (div_pos (by linarith) hz0) n))
              hNge
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hnR]
    calc (Real.log c / n - Real.log z + Real.log lam) * n
        = Real.log c + n * (Real.log lam - Real.log z) := by
          field_simp
          ring
      _ ≤ Real.log (wordCount δ n) := hlog
  have htendsto := tendsto_log_wordCount_div hhalf hδ1
  have htendsto2 : Tendsto
      (fun n : ℕ => Real.log c / n - Real.log z + Real.log lam)
      atTop (𝓝 (-Real.log z + Real.log lam)) := by
    have h1 : Tendsto (fun n : ℕ => Real.log c / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 := (h1.sub (tendsto_const_nhds (x := Real.log z))).add
      (tendsto_const_nhds (x := Real.log lam))
    simpa using h2
  have hge : -Real.log z + Real.log lam ≤ entropy δ := by
    refine le_of_tendsto_of_tendsto htendsto2 htendsto ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hbound n hn
  have hloglam : 0 < Real.log lam := Real.log_pos hlam
  linarith


/-- Identification of the entropy (§3, "First returns"):
`entropy δ = h δ` in the window.  Upper bound from
`entropy δ ≤ -log z` for `z < z*`, lower bound from
`-log z < entropy δ` for `z > z*`, letting `z → z*` on both
sides.  This is the step the paper summarises as
"`h δ` is the topological entropy of `Ωδ`". -/
theorem entropy_eq_h {δ : ℝ} (hδ : δ ∈ window) :
    entropy δ = h δ := by
  obtain ⟨hzstar, -⟩ := zStar_spec hδ
  have htendsto : Tendsto (fun z : ℝ => -Real.log z)
      (𝓝 (zStar δ)) (𝓝 (h δ)) := by
    unfold h
    exact (Real.continuousAt_log hzstar.1.ne').neg
  apply le_antisymm
  · refine le_of_tendsto_of_tendsto tendsto_const_nhds
      (htendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio (zStar δ)))) ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (Ioi_mem_nhds hzstar.1),
      self_mem_nhdsWithin] with z hz0 hzlt
    exact entropy_le_neg_log_of_lt_zStar hδ hz0 hzlt
  · refine le_of_tendsto_of_tendsto
      (htendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (zStar δ))))
      tendsto_const_nhds ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (Iio_mem_nhds hzstar.2),
      self_mem_nhdsWithin] with z hz1 hzgt
    exact (neg_log_lt_entropy_of_zStar_lt hδ hzgt hz1).le

/-- Monotonicity of `h` on the window (§3, "Strictly
increasing"): `Ωδ ⊆ Ωδ'` gives `entropy δ ≤ entropy δ'`
(stage 5), and `entropy = h` by the first-return
identification. -/
theorem monotoneOn_h_window : MonotoneOn h window := by
  intro δ hδ δ' hδ' hle
  rw [← entropy_eq_h hδ, ← entropy_eq_h hδ']
  exact entropy_mono (half_lt_of_mem_window hδ).le hle
    (window_bounds hδ').2.1

/-- Strict monotonicity of `dim` on the window: the first
component of Theorem 3.2(3), now unconditional (stage 2
reduction plus monotonicity of `h`). -/
theorem strictMonoOn_dim_window : StrictMonoOn dim window :=
  strictMonoOn_dim_of_monotoneOn_h monotoneOn_h_window


/-! ## Stage 7: continuity of `h` (list item 9) and assembly (item 10)

Right continuity comes from word counts: for fixed `n`, the word
count `Nn(δ')` is eventually constant as `δ' ↓ δ` (a word that
does not occur at `δ` fails a constraint strictly, by the finite
characterisation `mem_wordSet_iff_extendOne`, and the constraint
series is right-continuous in the parameter), and
`entropy δ = infₙ (log Nn)/n` with `entropy` non-decreasing then
gives right continuity of `entropy`, hence of `h = entropy`.

Left continuity follows the paper (§3, "Continuous"): for
`z ∈ (z*(δ), 1)` it suffices that `Gδ'(z) > 1` for `δ' < δ`
close to `δ`, since then `z*(δ') < z` and
`h δ' > -log z`.  If the forced path never stops exactly at
`δX`, a finite set of return lengths with `∑ zᵐ > 1` is
preserved for `δ'` near `δ` (all comparisons are strict and
the forced path at a fixed index is continuous in the
parameter).  If it stops exactly at `sₖ₀ = δX`, with
`n* = k₀ + 1` the largest return length, then for `δ'` near
`δ` the path repeats the block of length `n*`: either it stops
after `j + 1` blocks, giving the return lengths
`m + i·n*` (`m ∈ Aδ`, `m < n*`, `i ≤ j`) and `(j+1)·n*`, or it
repeats `r` blocks, giving `m + i·n*` for `i < r`; in both
cases a finite partial sum of `Gδ'(z)` exceeds `1` for `r`
large, since `P(z) := ∑_{m ∈ Aδ, m < n*} zᵐ` satisfies
`P(z) + z^{n*} = Gδ(z) > 1`. -/

/-- The set of ratios `(log Nn)/n`, `n ≥ 1`, is bounded below
(by `0`) in the window range `1/2 ≤ δ < 1`. -/
theorem entropy_bddBelow {δ : ℝ} (hδ : 1 / 2 ≤ δ) (hδ1 : δ < 1) :
    BddBelow ((fun n : ℕ => Real.log (wordCount δ n) / n)
      '' Set.Ici 1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, -, rfl⟩
  apply div_nonneg _ (Nat.cast_nonneg n)
  apply Real.log_nonneg
  exact_mod_cast wordCount_pos hδ hδ1 n

/-- Entropy is at most each ratio `(log Nn)/n`, `n ≥ 1`. -/
theorem entropy_le_log_wordCount_div {δ : ℝ} (hδ : 1 / 2 ≤ δ)
    (hδ1 : δ < 1) {n : ℕ} (hn : 1 ≤ n) :
    entropy δ ≤ Real.log (wordCount δ n) / n :=
  csInf_le (entropy_bddBelow hδ hδ1) ⟨n, hn, rfl⟩

/-- Word counts are eventually constant from the right: for
`δ` in the window and fixed `n`,
`wordCount δ' n = wordCount δ n` for `δ' ↓ δ` close.
Words occurring at `δ` occur at every `δ' > δ`
(`codingSet_mono`); a binary word not occurring at `δ` fails
some constraint of its extension by `1`s strictly
(`mem_wordSet_iff_extendOne`), and the constraint series is
right-continuous in the parameter (`tendsto_coding_sum`), so
it still fails for `δ'` close above `δ`.  There are finitely
many binary words. -/
theorem wordCount_eventually_eq_right {δ : ℝ} (hδ : δ ∈ window)
    (n : ℕ) :
    ∀ᶠ δ' in 𝓝[>] δ, wordCount δ' n = wordCount δ n := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  -- The finite set of binary words of length `n`.
  set B : Finset (Fin n → ℕ) :=
    Fintype.piFinset (fun _ : Fin n => ({0, 1} : Finset ℕ)) with hB
  have hbin_of_mem : ∀ w ∈ B, ∀ i, w i ≤ 1 := by
    intro w hw i
    rw [hB, Fintype.mem_piFinset] at hw
    have hi := hw i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    omega
  have hmem_of_bin : ∀ w : Fin n → ℕ, (∀ i, w i ≤ 1) → w ∈ B := by
    intro w hw
    rw [hB, Fintype.mem_piFinset]
    intro i
    have hi := hw i
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  -- Each binary word that does not occur at `δ` eventually
  -- does not occur at `δ' ↓ δ`.
  have hword : ∀ w ∈ B, ∀ᶠ δ' in 𝓝[>] δ,
      w ∈ wordSet δ' n → w ∈ wordSet δ n := by
    intro w hwB
    by_cases hw : w ∈ wordSet δ n
    · exact Eventually.of_forall (fun _ _ => hw)
    · have hw01 : ∀ i, w i ≤ 1 := hbin_of_mem w hwB
      have hext01 : ∀ i, extendOne w i ≤ 1 := by
        intro i
        unfold extendOne
        by_cases hi : i < n
        · simp only [hi, dif_pos]
          exact hw01 ⟨i, hi⟩
        · simp only [hi, dif_neg, not_false_eq_true, le_refl]
      have hnot : extendOne w ∉ codingSet δ := by
        intro hext
        exact hw ((mem_wordSet_iff_extendOne hδ0.le hδ1).2
          ⟨hw01, hext⟩)
      obtain ⟨k, hk⟩ : ∃ k, (∑' i, (extendOne w (k + i) : ℝ)
          * δ ^ (i + 1)) < 1 := by
        by_contra hcon
        push_neg at hcon
        exact hnot ⟨hext01, hcon⟩
      have htend := tendsto_coding_sum hδ0.le hδ1 hext01 k
      have hev : ∀ᶠ δ' in 𝓝[>] δ,
          (∑' i, (extendOne w (k + i) : ℝ) * δ' ^ (i + 1)) < 1 :=
        htend.eventually (Iio_mem_nhds hk)
      have hwindow : ∀ᶠ δ' in 𝓝[>] δ, δ' ∈ window := by
        rw [eventually_nhdsWithin_iff]
        filter_upwards [Iio_mem_nhds hδ.2] with δ' hδ' hgt
        exact ⟨lt_trans hδ.1 hgt, hδ'⟩
      filter_upwards [hev, hwindow] with δ' hsum hδ' hw'
      obtain ⟨hδ'0, hδ'1, -⟩ := window_bounds hδ'
      obtain ⟨-, hext'⟩ :=
        (mem_wordSet_iff_extendOne hδ'0.le hδ'1).1 hw'
      exact absurd (hext'.2 k) (not_le.2 hsum)
  have hwindow : ∀ᶠ δ' in 𝓝[>] δ, δ' ∈ window ∧ δ < δ' := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hδ.2] with δ' hδ' hgt
    exact ⟨⟨lt_trans hδ.1 hgt, hδ'⟩, hgt⟩
  filter_upwards [(eventually_all_finset B).2 hword, hwindow]
    with δ' hall hδ'w
  obtain ⟨hδ', hlt⟩ := hδ'w
  obtain ⟨hδ'0, hδ'1, -⟩ := window_bounds hδ'
  have hset : wordSet δ' n = wordSet δ n := by
    apply Set.Subset.antisymm
    · intro w hw
      obtain ⟨hw01, -⟩ :=
        (mem_wordSet_iff_extendOne hδ'0.le hδ'1).1 hw
      exact hall w (hmem_of_bin w hw01) hw
    · intro w hw
      obtain ⟨e, he, hwe⟩ := hw
      exact ⟨e, codingSet_mono hδ0.le hlt.le hδ'1 he, hwe⟩
  rw [wordCount, wordCount, hset]

/-- Right continuity of the entropy in the window: `entropy`
is non-decreasing, and for `n` with `(log Nn(δ))/n` close to
`entropy δ`, word counts at `δ' ↓ δ` eventually equal those
at `δ`, so `entropy δ' ≤ (log Nn(δ))/n`. -/
theorem tendsto_entropy_right {δ : ℝ} (hδ : δ ∈ window) :
    Tendsto entropy (𝓝[>] δ) (𝓝 (entropy δ)) := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  have hhalf : 1 / 2 ≤ δ := (half_lt_of_mem_window hδ).le
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htend := tendsto_log_wordCount_div hhalf hδ1
  obtain ⟨n, hnlt, hn1⟩ :=
    ((htend.eventually
      (Iio_mem_nhds (by linarith : entropy δ < entropy δ + ε))).and
      (eventually_ge_atTop 1)).exists
  have hwindow : ∀ᶠ δ' in 𝓝[>] δ, δ' ∈ window ∧ δ < δ' := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hδ.2] with δ' hδ' hgt
    exact ⟨⟨lt_trans hδ.1 hgt, hδ'⟩, hgt⟩
  filter_upwards [wordCount_eventually_eq_right hδ n, hwindow]
    with δ' hcount hδ'w
  obtain ⟨hδ', hlt⟩ := hδ'w
  obtain ⟨-, hδ'1, -⟩ := window_bounds hδ'
  have hhalf' : 1 / 2 ≤ δ' := le_trans hhalf hlt.le
  have hle : entropy δ ≤ entropy δ' :=
    entropy_mono hhalf hlt.le hδ'1
  have hupper : entropy δ' < entropy δ + ε := by
    calc entropy δ'
        ≤ Real.log (wordCount δ' n) / n :=
          entropy_le_log_wordCount_div hhalf' hδ'1 hn1
      _ = Real.log (wordCount δ n) / n := by rw [hcount]
      _ < entropy δ + ε := hnlt
  rw [Real.dist_eq]
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- Right continuity of `h` in the window, from
`entropy = h` (`entropy_eq_h`). -/
theorem tendsto_h_right_cont {δ : ℝ} (hδ : δ ∈ window) :
    Tendsto h (𝓝[>] δ) (𝓝 (h δ)) := by
  have hwindow : ∀ᶠ δ' in 𝓝[>] δ, δ' ∈ window := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hδ.2] with δ' hδ' hgt
    exact ⟨lt_trans hδ.1 hgt, hδ'⟩
  have hev : entropy =ᶠ[𝓝[>] δ] h := by
    filter_upwards [hwindow] with δ' hδ'
    exact entropy_eq_h hδ'
  have := Tendsto.congr' hev (tendsto_entropy_right hδ)
  rwa [entropy_eq_h hδ] at this

/-- If the forced path hits `1` at index `j`, it is `0` from
index `j + 1` on: `sⱼ₊₁ = (1 - 1)/δ = 0` and then
`sₜ₊₁ = sₜ/δ = 0`.  In particular `sⱼ = 1` can only occur
after the last return length minus one. -/
theorem forcedPath_eq_zero_of_eq_one {δ : ℝ} {j : ℕ}
    (hj : forcedPath δ j = 1) :
    ∀ t, j + 1 ≤ t → forcedPath δ t = 0 := by
  have h : ∀ d : ℕ, forcedPath δ (j + 1 + d) = 0 := by
    intro d
    induction d with
    | zero =>
      simp only [add_zero]
      rw [forcedPath_succ_of_ge_one hj.ge, hj]
      simp
    | succ d ih =>
      have hidx : j + 1 + (d + 1) = (j + 1 + d) + 1 := by omega
      rw [hidx, forcedPath_succ_of_lt_one (by rw [ih]; norm_num), ih]
      simp
  intro t ht
  have hidx : t = j + 1 + (t - (j + 1)) := by omega
  rw [hidx]
  exact h _

/-- Before an index where the forced path is positive, it
never equals `1` (otherwise it would be `0` there). -/
theorem forcedPath_ne_one_of_lt_of_pos {δ : ℝ} {j k : ℕ}
    (hjk : j < k) (hk : 0 < forcedPath δ k) :
    forcedPath δ j ≠ 1 := by
  intro hj
  have h0 := forcedPath_eq_zero_of_eq_one hj k (by omega)
  linarith

/-- The forced path at a fixed index is continuous in the
parameter at `δ` in the window, provided no earlier state
equals `1` (so every branch choice is locally constant).
`X` is continuous (`continuousAt_X`) and each step divides
by the parameter. -/
theorem tendsto_forcedPath_of_ne_one {δ : ℝ} (hδ : δ ∈ window)
    {k : ℕ} (hbranch : ∀ j < k, forcedPath δ j ≠ 1) :
    Tendsto (fun δ' => forcedPath δ' k) (𝓝 δ)
      (𝓝 (forcedPath δ k)) := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  induction k with
  | zero =>
    show Tendsto (fun δ' => forcedPath δ' 0) (𝓝 δ)
      (𝓝 (forcedPath δ 0))
    exact (continuousAt_X hδ0.ne' hδ1.ne).tendsto
  | succ k ih =>
    have ih' := ih (fun j hj =>
      hbranch j (lt_trans hj (Nat.lt_succ_self k)))
    have hkne : forcedPath δ k ≠ 1 :=
      hbranch k (Nat.lt_succ_self k)
    rcases lt_or_gt_of_ne hkne with hklt | hkgt
    · have hev : (fun δ' => forcedPath δ' k / δ')
          =ᶠ[𝓝 δ] fun δ' => forcedPath δ' (k + 1) := by
        filter_upwards [ih'.eventually (Iio_mem_nhds hklt)]
          with δ' hδ'
        exact (forcedPath_succ_of_lt_one hδ').symm
      refine Tendsto.congr' hev ?_
      have hlim := ih'.div tendsto_id hδ0.ne'
      rw [forcedPath_succ_of_lt_one hklt]
      simpa only [Pi.div_def, Pi.sub_def, id_eq] using hlim
    · have hev : (fun δ' => (forcedPath δ' k - 1) / δ')
          =ᶠ[𝓝 δ] fun δ' => forcedPath δ' (k + 1) := by
        filter_upwards [ih'.eventually (Ioi_mem_nhds hkgt)]
          with δ' hδ'
        exact (forcedPath_succ_of_ge_one hδ'.le).symm
      refine Tendsto.congr' hev ?_
      have hlim := (ih'.sub_const 1).div tendsto_id hδ0.ne'
      rw [forcedPath_succ_of_ge_one hkgt.le]
      simpa only [Pi.div_def, Pi.sub_def, id_eq] using hlim

/-- `δ ↦ δX(δ)` is continuous at points of the window. -/
theorem tendsto_delta_mul_X_at {δ : ℝ} (hδ : δ ∈ window) :
    Tendsto (fun δ' => δ' * X δ') (𝓝 δ) (𝓝 (δ * X δ)) := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  exact (continuousAt_id.mul
    (continuousAt_X hδ0.ne' hδ1.ne)).tendsto

/-- Preservation of a return length under strict comparisons:
if `sₖ > δX` and every earlier state is strictly on one side
(`sⱼ < δX` or `sⱼ > 1`), then `k + 1 ∈ Aδ'` for all `δ'`
near `δ`, by continuity of the forced path at fixed indices
and of `δX`. -/
theorem eventually_mem_returnSet_succ {δ : ℝ} (hδ : δ ∈ window)
    {k : ℕ} (hfinal : δ * X δ < forcedPath δ k)
    (hguard : ∀ j < k,
      forcedPath δ j < δ * X δ ∨ 1 < forcedPath δ j) :
    ∀ᶠ δ' in 𝓝 δ, k + 1 ∈ returnSet δ' := by
  have hbranch : ∀ j < k, forcedPath δ j ≠ 1 := by
    intro j hj
    rcases hguard j hj with h | h
    · have hδX1 : δ * X δ < 1 := (window_X_bounds hδ).2.1
      exact ne_of_lt (lt_trans h hδX1)
    · exact ne_of_gt h
  have hfinal_ev : ∀ᶠ δ' in 𝓝 δ,
      δ' * X δ' < forcedPath δ' k := by
    have hdiff : Tendsto
        (fun δ' => forcedPath δ' k - δ' * X δ') (𝓝 δ)
        (𝓝 (forcedPath δ k - δ * X δ)) :=
      (tendsto_forcedPath_of_ne_one hδ hbranch).sub
        (tendsto_delta_mul_X_at hδ)
    have hev := hdiff.eventually
      (Ioi_mem_nhds (by linarith : (0 : ℝ)
        < forcedPath δ k - δ * X δ))
    filter_upwards [hev] with δ' hδ'
    linarith
  have hguard_ev : ∀ j ∈ Finset.range k,
      ∀ᶠ δ' in 𝓝 δ,
        forcedPath δ' j ∉ Set.Ico (δ' * X δ') 1 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hbranch_j : ∀ t < j, forcedPath δ t ≠ 1 :=
      fun t ht => hbranch t (lt_trans ht hj)
    have htend := tendsto_forcedPath_of_ne_one hδ hbranch_j
    rcases hguard j hj with h | h
    · have hdiff : Tendsto
          (fun δ' => forcedPath δ' j - δ' * X δ') (𝓝 δ)
          (𝓝 (forcedPath δ j - δ * X δ)) :=
        htend.sub (tendsto_delta_mul_X_at hδ)
      have hev := hdiff.eventually
        (Iio_mem_nhds (by linarith : forcedPath δ j - δ * X δ
          < (0 : ℝ)))
      filter_upwards [hev] with δ' hδ' hmem
      exact absurd hmem.1 (not_le.2 (by linarith))
    · have hev := htend.eventually (Ioi_mem_nhds h)
      filter_upwards [hev] with δ' hδ' hmem
      linarith [hmem.2]
  filter_upwards [hfinal_ev,
    (eventually_all_finset (Finset.range k)).2 hguard_ev]
    with δ' hfinal' hguard'
  exact ⟨k, rfl, hfinal'.le,
    fun j hj => hguard' j (Finset.mem_range.2 hj)⟩

/-- A finite partial sum of `Gδ'(z)` over return lengths is
at most `Gδ'(z)`, for `0 ≤ z < 1`. -/
theorem sum_pow_finset_returnSet_le_G {δ z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) {F : Finset ℕ}
    (hF : ∀ m ∈ F, m ∈ returnSet δ) :
    (∑ m ∈ F, z ^ m) ≤ G δ z := by
  refine le_trans ?_ (sum_pow_returnSet_le_G hz0 hz1
    (F.sum id))
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hF m hm⟩
    have hle : m ≤ F.sum id :=
      Finset.single_le_sum (fun i _ => Nat.zero_le i) hm
    omega
  · intro m _ _
    exact pow_nonneg hz0 m

/-- Strict comparisons at a return length whose final state
is not exactly `δX` and whose earlier states are never
exactly `δX` either: the final state is `> δX` and every
earlier state is `< δX` or `> 1`.  (Earlier states equal to
`1` are excluded because the final state is positive.) -/
theorem returnSet_strict_of_ne {δ : ℝ} (hδ : δ ∈ window)
    {k : ℕ} (hk : k + 1 ∈ returnSet δ)
    (hne : ∀ j ≤ k, forcedPath δ j ≠ δ * X δ) :
    δ * X δ < forcedPath δ k
      ∧ ∀ j < k,
        forcedPath δ j < δ * X δ ∨ 1 < forcedPath δ j := by
  obtain ⟨k', hk', hge, hguard⟩ := hk
  have hkk : k' = k := by omega
  rw [hkk] at hge hguard
  have hδXpos : 0 < δ * X δ := (window_X_bounds hδ).1
  have hfinal : δ * X δ < forcedPath δ k :=
    lt_of_le_of_ne hge (fun h => hne k le_rfl h.symm)
  refine ⟨hfinal, fun j hj => ?_⟩
  have hnotmem := hguard j hj
  have hjne : forcedPath δ j ≠ δ * X δ := hne j hj.le
  have hjne1 : forcedPath δ j ≠ 1 :=
    forcedPath_ne_one_of_lt_of_pos hj (lt_trans hδXpos hfinal)
  rcases lt_or_ge (forcedPath δ j) (δ * X δ) with h | h
  · exact Or.inl h
  · right
    rcases lt_or_ge (forcedPath δ j) 1 with h1 | h1
    · exact absurd ⟨h, h1⟩ hnotmem
    · exact lt_of_le_of_ne h1 (Ne.symm hjne1)


/-- Left-continuity input, non-stopping case: if the forced
path never stops exactly at `δX` (no index `k` with
`sₖ = δX` and no earlier stop), then for `z ∈ (z*(δ), 1)`,
`Gδ'(z) > 1` for all `δ'` near `δ`.  A finite set `F` of
return lengths with `∑_{m ∈ F} zᵐ > 1` exists since
`Gδ(z) > 1`; every `m ∈ F` has strict comparisons (its final
state is not `δX`, for that would be a first exact stop, and
neither is any earlier state), so `F ⊆ Aδ'` eventually. -/
theorem eventually_one_lt_G_of_not_stop_eq {δ : ℝ}
    (hδ : δ ∈ window) {z : ℝ} (hz : zStar δ < z) (hz1 : z < 1)
    (hno : ¬ ∃ k, forcedPath δ k = δ * X δ
      ∧ ∀ j < k, forcedPath δ j ∉ Set.Ico (δ * X δ) 1) :
    ∀ᶠ δ' in 𝓝 δ, 1 < G δ' z := by
  have hz0 : 0 < z := lt_trans (zStar_spec hδ).1.1 hz
  have hG : 1 < G δ z := one_lt_G_of_zStar_lt hδ hz hz1
  obtain ⟨F, hF, hFsum⟩ :=
    exists_finset_sum_pow_gt_one hz0.le hz1 hG
  have hpres : ∀ m ∈ F, ∀ᶠ δ' in 𝓝 δ, m ∈ returnSet δ' := by
    intro m hm
    obtain ⟨k, hmk, hge, hguard⟩ := hF m hm
    have hret : k + 1 ∈ returnSet δ := by
      rw [← hmk]
      exact hF m hm
    have hne : ∀ j ≤ k, forcedPath δ j ≠ δ * X δ := by
      intro j hjk hjeq
      apply hno
      refine ⟨j, hjeq, fun t ht => ?_⟩
      have hguard' : ∀ t < k,
          forcedPath δ t ∉ Set.Ico (δ * X δ) 1 := by
        intro t ht
        exact hguard t (by omega)
      exact hguard' t (lt_of_lt_of_le ht hjk)
    obtain ⟨hfinal, hstrict⟩ :=
      returnSet_strict_of_ne hδ hret hne
    have hev := eventually_mem_returnSet_succ hδ hfinal hstrict
    filter_upwards [hev] with δ' hδ'
    rw [hmk]
    exact hδ'
  filter_upwards [(eventually_all_finset F).2 hpres]
    with δ' hδ'
  exact lt_of_lt_of_le hFsum
    (sum_pow_finset_returnSet_le_G hz0.le hz1 hδ')


/-- In the exact stopping case `sₖ₀ = δX`, the formal forced
path is periodic with period `k₀ + 1`: `sₖ₀₊₁ = sₖ₀/δ = X
= s₀`, and the recursion then repeats. -/
theorem forcedPath_add_period {δ : ℝ} (hδ : δ ∈ window)
    {k0 : ℕ} (hk0 : forcedPath δ k0 = δ * X δ) :
    ∀ t, forcedPath δ (t + (k0 + 1)) = forcedPath δ t := by
  obtain ⟨hδ0, -, -⟩ := window_bounds hδ
  have hδX1 : δ * X δ < 1 := (window_X_bounds hδ).2.1
  have hper0 : forcedPath δ (k0 + 1) = forcedPath δ 0 := by
    rw [forcedPath_succ_of_lt_one (by rw [hk0]; exact hδX1), hk0]
    show δ * X δ / δ = X δ
    exact mul_div_cancel_left₀ (X δ) hδ0.ne'
  intro t
  induction t with
  | zero =>
    simpa using hper0
  | succ t ih =>
    have hidx : t + 1 + (k0 + 1) = (t + (k0 + 1)) + 1 := by omega
    rw [hidx]
    rcases le_or_lt 1 (forcedPath δ t) with hR | hL
    · rw [forcedPath_succ_of_ge_one (ih.symm ▸ hR),
        forcedPath_succ_of_ge_one hR, ih]
    · rw [forcedPath_succ_of_lt_one (ih.symm ▸ hL),
        forcedPath_succ_of_lt_one hL, ih]

/-- Hence in the exact stopping case every state equals the
state at its index modulo the period `k₀ + 1`. -/
theorem forcedPath_eq_mod_period {δ : ℝ} (hδ : δ ∈ window)
    {k0 : ℕ} (hk0 : forcedPath δ k0 = δ * X δ) (t : ℕ) :
    forcedPath δ t = forcedPath δ (t % (k0 + 1)) := by
  have hper := forcedPath_add_period hδ hk0
  have haux : ∀ q j : ℕ,
      forcedPath δ (j + q * (k0 + 1)) = forcedPath δ j := by
    intro q
    induction q with
    | zero =>
      intro j
      simp
    | succ q ih =>
      intro j
      have hidx : j + (q + 1) * (k0 + 1)
          = (j + q * (k0 + 1)) + (k0 + 1) := by ring
      rw [hidx, hper, ih]
  have hdecomp : t = t % (k0 + 1)
      + (t / (k0 + 1)) * (k0 + 1) := by
    simpa [mul_comm] using (Nat.mod_add_div t (k0 + 1)).symm
  conv_lhs => rw [hdecomp]
  exact haux _ _

/-- In the exact stopping case there are no return lengths
beyond `n* = k₀ + 1` (the guard excludes them), so `Gδ(z)`
is the finite sum over return lengths `≤ n*`, which splits
as `P(z) + z^{n*}` with
`P(z) = ∑_{m ∈ Aδ, m < n*} zᵐ`. -/
theorem G_eq_sum_add_pow_of_stop_eq {δ z : ℝ} (hδ : δ ∈ window)
    (hz0 : 0 ≤ z) (hz1 : z < 1) {k0 : ℕ}
    (hk0 : forcedPath δ k0 = δ * X δ)
    (hguard : ∀ j < k0,
      forcedPath δ j ∉ Set.Ico (δ * X δ) 1) :
    G δ z = (∑ m ∈ (Finset.range (k0 + 1)).filter
        (· ∈ returnSet δ), z ^ m) + z ^ (k0 + 1) := by
  have hδX1 : δ * X δ < 1 := (window_X_bounds hδ).2.1
  have hA_le : ∀ m ∈ returnSet δ, m ≤ k0 + 1 := by
    intro m hm
    by_contra hgt
    push_neg at hgt
    obtain ⟨k, hmk, -, hguardm⟩ := hm
    have hkgt : k0 < k := by omega
    exact hguardm k0 hkgt ⟨hk0.ge, by rw [hk0]; exact hδX1⟩
  have hnStar : k0 + 1 ∈ returnSet δ :=
    ⟨k0, rfl, hk0.ge, hguard⟩
  have hG_eq : G δ z
      = ∑ m ∈ (Finset.range (k0 + 2)).filter
          (· ∈ returnSet δ), z ^ m := by
    rw [G_eq_tsum_indicator hz0 hz1]
    rw [tsum_eq_sum (s := Finset.range (k0 + 1)) ?_]
    · have hsum_eq : (∑ m ∈ (Finset.range (k0 + 2)).filter
            (· ∈ returnSet δ), z ^ m)
          = ∑ k ∈ Finset.range (k0 + 1),
            (if k + 1 ∈ returnSet δ then z ^ (k + 1) else 0) := by
        rw [Finset.sum_filter, Finset.sum_range_succ']
        have h0 : (if (0 : ℕ) ∈ returnSet δ then z ^ 0 else 0)
            = 0 := by
          rw [if_neg]
          rintro ⟨k, hk, -, -⟩
          omega
        rw [h0, add_zero]
      rw [hsum_eq]
    · intro k hk
      rw [Finset.mem_range] at hk
      push_neg at hk
      rw [if_neg]
      intro hmem
      have hle := hA_le (k + 1) hmem
      omega
  rw [hG_eq]
  have hrange : Finset.range (k0 + 2)
      = insert (k0 + 1) (Finset.range (k0 + 1)) := by
    rw [show k0 + 2 = (k0 + 1) + 1 by omega, Finset.range_add_one]
  rw [hrange, Finset.filter_insert, if_pos hnStar,
    Finset.sum_insert]
  · ring
  · simp only [Finset.mem_filter, Finset.mem_range]
    omega

/-- The algebra of the stopping case (paper §3): if
`P + q > 1` with `0 < q < 1`, then for every `j`,
`P·∑_{i<j+1} qⁱ + q^{j+1} > 1`.  Indeed
`(1-q)(P·∑_{i<j+1}qⁱ + q^{j+1})
= P(1-q^{j+1}) + (1-q)q^{j+1}
> (1-q)(1-q^{j+1}) + (1-q)q^{j+1} = 1-q`. -/
theorem one_lt_P_mul_geom_add_pow {P q : ℝ}
    (hPq : 1 < P + q) (hq0 : 0 < q) (hq1 : q < 1) (j : ℕ) :
    1 < P * (∑ i ∈ Finset.range (j + 1), q ^ i) + q ^ (j + 1) := by
  have hgeom : (∑ i ∈ Finset.range (j + 1), q ^ i) * (q - 1)
      = q ^ (j + 1) - 1 := geom_sum_mul q (j + 1)
  have hqpow : q ^ (j + 1) < 1 :=
    pow_lt_one₀ hq0.le hq1 (by omega)
  have hpos : (0 : ℝ) < 1 - q := by linarith
  have hmul : (1 - q)
      * (P * (∑ i ∈ Finset.range (j + 1), q ^ i) + q ^ (j + 1))
      > 1 - q := by
    have hPgt : 1 - q < P := by linarith
    have h1 : (1 - q) * (1 - q ^ (j + 1))
        < P * (1 - q ^ (j + 1)) :=
      mul_lt_mul_of_pos_right hPgt (by linarith)
    nlinarith [hgeom, h1]
  have hmul' : (1 - q) * 1
      < (1 - q)
        * (P * (∑ i ∈ Finset.range (j + 1), q ^ i)
          + q ^ (j + 1)) := by
    simpa using hmul
  exact lt_of_mul_lt_mul_left hmul' hpos.le


/-- Guard step for block repetition.  Suppose that for every
block `i < r` and offset `j < k₀ + 1`, the state
`s_{i(k₀+1)+j}(δ')` is `< 1` at the block end `j = k₀` and
strictly on one side (`< δ'X'` or `> 1`) before it.  Then
every state at an index `u < t < r(k₀+1)` is outside the
stopping interval `[δ'X', 1)`, provided no earlier block end
before `t` is stopping (`δ'X' ≤ s_{i'(k₀+1)+k₀}(δ')`). -/
theorem forcedPath_not_mem_Ico_of_lt {δ δ' : ℝ} {k0 r t : ℕ}
    (hQ : ∀ i < r, ∀ j < k0 + 1,
      (j = k0 → forcedPath δ' (i * (k0 + 1) + j) < 1)
      ∧ (j < k0 →
        (forcedPath δ' (i * (k0 + 1) + j) < δ' * X δ'
          ∨ 1 < forcedPath δ' (i * (k0 + 1) + j))
        ∧ (j + 1 ∈ returnSet δ
          → δ' * X δ' < forcedPath δ' (i * (k0 + 1) + j))))
    (ht : t < r * (k0 + 1))
    (hstop_t : ∀ i', i' * (k0 + 1) + k0 < t
      → ¬ δ' * X δ' ≤ forcedPath δ' (i' * (k0 + 1) + k0))
    {u : ℕ} (hu : u < t) :
    forcedPath δ' u ∉ Set.Ico (δ' * X δ') 1 := by
  set iu : ℕ := u / (k0 + 1) with hiu_def
  set ju : ℕ := u % (k0 + 1) with hju_def
  have hju : ju < k0 + 1 := Nat.mod_lt _ (by omega)
  have hiu : iu < r := by
    rw [hiu_def, Nat.div_lt_iff_lt_mul (by omega : 0 < k0 + 1)]
    exact lt_trans hu ht
  have hdecomp : u = iu * (k0 + 1) + ju := by
    rw [hiu_def, hju_def]
    have h := Nat.div_add_mod u (k0 + 1)
    rw [mul_comm (k0 + 1) (u / (k0 + 1))] at h
    exact h.symm
  rcases eq_or_lt_of_le (by omega : ju ≤ k0) with hju_eq | hju_lt
  · -- Block end: not stopping by assumption.
    have hnot := hstop_t iu (by
      have h1 : iu * (k0 + 1) + k0 = u := by omega
      rw [h1]
      exact hu)
    rw [hdecomp, hju_eq]
    intro hmem
    exact hnot hmem.1
  · have hdisj := ((hQ iu hiu ju hju).2 hju_lt).1
    rw [hdecomp]
    intro hmem
    rcases hdisj with h | h
    · exact absurd hmem.1 (not_le.2 h)
    · linarith [hmem.2]

/-- Shifted return lengths from block repetition: under the
block hypotheses `hQ` (as in
`forcedPath_not_mem_Ico_of_lt`), if no block end before the
relevant block is stopping, then every shifted length
`i(k₀+1) + m` with `i < R ≤ r` and `m ∈ Aδ`, `m < k₀ + 1`,
is a return length at `δ'`.  The corresponding finite set
has `z`-sum `P(z)·∑_{i<R} (z^{k₀+1})ⁱ` and all its elements
are `< R(k₀+1)`. -/
theorem exists_shifted_return_finset {δ δ' z : ℝ} {k0 r R : ℕ}
    (hR : R ≤ r)
    (hQ : ∀ i < r, ∀ j < k0 + 1,
      (j = k0 → forcedPath δ' (i * (k0 + 1) + j) < 1)
      ∧ (j < k0 →
        (forcedPath δ' (i * (k0 + 1) + j) < δ' * X δ'
          ∨ 1 < forcedPath δ' (i * (k0 + 1) + j))
        ∧ (j + 1 ∈ returnSet δ
          → δ' * X δ' < forcedPath δ' (i * (k0 + 1) + j))))
    (hnostop : ∀ i < R, ∀ i' < i,
      ¬ δ' * X δ' ≤ forcedPath δ' (i' * (k0 + 1) + k0)) :
    ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ returnSet δ')
      ∧ (∑ x ∈ S, z ^ x)
        = (∑ m ∈ (Finset.range (k0 + 1)).filter
            (· ∈ returnSet δ), z ^ m)
          * ∑ i ∈ Finset.range R, (z ^ (k0 + 1)) ^ i
      ∧ ∀ x ∈ S, x < R * (k0 + 1) := by
  set F0 : Finset ℕ := (Finset.range (k0 + 1)).filter
    (· ∈ returnSet δ) with hF0
  refine ⟨(Finset.range R ×ˢ F0).image
    (fun pair => pair.1 * (k0 + 1) + pair.2), ?_, ?_, ?_⟩
  · -- Every shifted length is a return length at `δ'`.
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨⟨i, m⟩, hpair, rfl⟩ := hx
    rw [Finset.mem_product, Finset.mem_range] at hpair
    obtain ⟨hiR, hmF0⟩ := hpair
    rw [hF0, Finset.mem_filter, Finset.mem_range] at hmF0
    obtain ⟨hm_lt, hm_ret⟩ := hmF0
    have hm_pos : 1 ≤ m := returnSet_pos hm_ret
    have hi_r : i < r := lt_of_lt_of_le hiR hR
    -- Final state, from `hQ` at offset `m - 1 < k₀`.
    have hm1_lt : m - 1 < k0 := by omega
    have hfinal : δ' * X δ'
        < forcedPath δ' (i * (k0 + 1) + (m - 1)) := by
      have h := ((hQ i hi_r (m - 1) (by omega)).2 hm1_lt).2
      apply h
      have : m - 1 + 1 = m := by omega
      rw [this]
      exact hm_ret
    refine ⟨i * (k0 + 1) + (m - 1), by
      show i * (k0 + 1) + m = i * (k0 + 1) + (m - 1) + 1
      omega, hfinal.le, ?_⟩
    intro u hu
    apply forcedPath_not_mem_Ico_of_lt hQ _ _ hu
    · -- `i(k₀+1) + (m-1) < r(k₀+1)`
      calc i * (k0 + 1) + (m - 1)
          < i * (k0 + 1) + (k0 + 1) := by omega
        _ = (i + 1) * (k0 + 1) := by ring
        _ ≤ r * (k0 + 1) :=
            Nat.mul_le_mul_right _ hi_r
    · -- No earlier block end is stopping.
      intro i' hi'
      apply hnostop i hiR i'
      by_contra hge
      push_neg at hge
      have hle : i * (k0 + 1) + k0
          ≤ i' * (k0 + 1) + k0 :=
        Nat.add_le_add_right
          (Nat.mul_le_mul_right _ hge) k0
      omega
  · -- The `z`-sum over shifted lengths.
    have hinj : Set.InjOn
        (fun pair : ℕ × ℕ => pair.1 * (k0 + 1) + pair.2)
        ↑(Finset.range R ×ˢ F0) := by
      intro ⟨i, m⟩ h1 ⟨i', m'⟩ h2 heq
      simp only [Finset.coe_product, Finset.coe_range,
        Set.mem_prod, Set.mem_Iio] at h1 h2
      have hmF0 : m ∈ F0 := h1.2
      have hm'F0 : m' ∈ F0 := h2.2
      rw [hF0, Finset.mem_filter, Finset.mem_range] at hmF0 hm'F0
      have hm_lt : m < k0 + 1 := hmF0.1
      have hm'_lt : m' < k0 + 1 := hm'F0.1
      -- simp only [] at heq (no progress in new Mathlib)
      have hmod : m = m' := by
        have h1mod : (i * (k0 + 1) + m) % (k0 + 1) = m := by
          rw [add_comm, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt hm_lt]
        have h2mod : (i' * (k0 + 1) + m') % (k0 + 1) = m' := by
          rw [add_comm, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt hm'_lt]
        have h := congrArg (· % (k0 + 1)) heq
        simp only [] at h
        rw [h1mod, h2mod] at h
        exact h
      subst hmod
      have hi_eq : i = i' := by
        have h := Nat.add_right_cancel heq
        exact Nat.mul_right_cancel (by omega) h
      exact Prod.ext hi_eq rfl
    rw [Finset.sum_image hinj]
    have hterm : ∀ i m : ℕ,
        z ^ (i * (k0 + 1) + m) = (z ^ (k0 + 1)) ^ i * z ^ m := by
      intro i m
      rw [pow_add]
      congr 1
      rw [mul_comm i (k0 + 1), pow_mul]
    calc (∑ pair ∈ Finset.range R ×ˢ F0,
          z ^ (pair.1 * (k0 + 1) + pair.2))
        = ∑ i ∈ Finset.range R, ∑ m ∈ F0,
            (z ^ (k0 + 1)) ^ i * z ^ m := by
          rw [Finset.sum_product]
          exact Finset.sum_congr rfl (fun i _ =>
            Finset.sum_congr rfl (fun m _ => hterm i m))
      _ = (∑ i ∈ Finset.range R, (z ^ (k0 + 1)) ^ i)
            * ∑ m ∈ F0, z ^ m :=
          (Finset.sum_mul_sum _ _ _ _).symm
      _ = (∑ m ∈ (Finset.range (k0 + 1)).filter
              (· ∈ returnSet δ), z ^ m)
            * ∑ i ∈ Finset.range R, (z ^ (k0 + 1)) ^ i := by
          rw [mul_comm]
  · -- Bound on shifted lengths.
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨⟨i, m⟩, hpair, rfl⟩ := hx
    rw [Finset.mem_product, Finset.mem_range] at hpair
    obtain ⟨hiR, hmF0⟩ := hpair
    rw [hF0, Finset.mem_filter, Finset.mem_range] at hmF0
    calc i * (k0 + 1) + m
        < i * (k0 + 1) + (k0 + 1) := by omega
      _ = (i + 1) * (k0 + 1) := by ring
      _ ≤ R * (k0 + 1) := Nat.mul_le_mul_right _ hiR


/-- Left-continuity input, exact stopping case: if the
forced path stops exactly at `sₖ₀ = δX` with no earlier
stop, then for `z ∈ (z*(δ), 1)`, `Gδ'(z) > 1` for all `δ'`
near `δ` (paper §3, "Continuous").  Write `n* = k₀ + 1`,
`P(z) = ∑_{m ∈ Aδ, m < n*} zᵐ`, `q = z^{n*}`; then
`P(z) + q = Gδ(z) > 1`, so `P(z)·∑_{i<r} qⁱ > 1` for some
`r`.  For `δ'` near `δ`, the forced path at the finitely
many indices `< r·n*` has the same strict comparisons as at
`δ`, where it is periodic with period `n*`
(`forcedPath_eq_mod_period`).  Either some block end
`i·n* + k₀` (`i < r`) is stopping at `δ'` — take the first
such `j`; then the shifted return lengths `m + i·n*`
(`m ∈ Aδ`, `m < n*`, `i ≤ j`) and `(j+1)·n*` are return
lengths at `δ'`, with `z`-sum
`P(z)·∑_{i<j+1} qⁱ + q^{j+1} > 1` — or no block end stops,
and the shifted lengths for `i < r` already have `z`-sum
`P(z)·∑_{i<r} qⁱ > 1`. -/
theorem eventually_one_lt_G_of_stop_eq {δ : ℝ}
    (hδ : δ ∈ window) {z : ℝ} (hz : zStar δ < z) (hz1 : z < 1)
    {k0 : ℕ} (hk0 : forcedPath δ k0 = δ * X δ)
    (hguard : ∀ j < k0,
      forcedPath δ j ∉ Set.Ico (δ * X δ) 1) :
    ∀ᶠ δ' in 𝓝 δ, 1 < G δ' z := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  have hδXpos : 0 < δ * X δ := (window_X_bounds hδ).1
  have hδX1 : δ * X δ < 1 := (window_X_bounds hδ).2.1
  have hz0 : 0 < z := lt_trans (zStar_spec hδ).1.1 hz
  have hG : 1 < G δ z := one_lt_G_of_zStar_lt hδ hz hz1
  set P : ℝ := ∑ m ∈ (Finset.range (k0 + 1)).filter
    (· ∈ returnSet δ), z ^ m with hP_def
  set q : ℝ := z ^ (k0 + 1) with hq_def
  have hPq : 1 < P + q := by
    have h := G_eq_sum_add_pow_of_stop_eq hδ hz0.le hz1 hk0 hguard
    rw [hP_def, hq_def, ← h]
    exact hG
  have hq0 : 0 < q := pow_pos hz0 _
  have hq1 : q < 1 := pow_lt_one₀ hz0.le hz1 (by omega)
  -- Choose `r` with `P·∑_{i<r} qⁱ > 1`.
  obtain ⟨r, hr⟩ : ∃ r, 1 < P * ∑ i ∈ Finset.range r, q ^ i := by
    have hlim : Tendsto
        (fun r : ℕ => P * ∑ i ∈ Finset.range r, q ^ i) atTop
        (𝓝 (P * (1 - q)⁻¹)) :=
      ((hasSum_geometric_of_lt_one hq0.le hq1).tendsto_sum_nat).const_mul P
    have hlim_gt : 1 < P * (1 - q)⁻¹ := by
      rw [← div_eq_mul_inv, lt_div_iff₀ (by linarith : (0:ℝ) < 1 - q)]
      linarith
    obtain ⟨r, hr⟩ :=
      (hlim.eventually (Ioi_mem_nhds hlim_gt)).exists
    exact ⟨r, hr⟩
  -- Strict comparisons at `δ` before the stop.
  have hstrict0 : ∀ j < k0,
      forcedPath δ j < δ * X δ ∨ 1 < forcedPath δ j := by
    intro j hj
    have hjne : forcedPath δ j ≠ δ * X δ := by
      intro hjeq
      exact hguard j hj ⟨hjeq.ge, by rw [hjeq]; exact hδX1⟩
    have hjne1 : forcedPath δ j ≠ 1 :=
      forcedPath_ne_one_of_lt_of_pos hj (by rw [hk0]; exact hδXpos)
    rcases lt_or_ge (forcedPath δ j) (δ * X δ) with h | h
    · exact Or.inl h
    · right
      rcases lt_or_ge (forcedPath δ j) 1 with h1 | h1
      · exact absurd ⟨h, h1⟩ (hguard j hj)
      · exact lt_of_le_of_ne h1 (Ne.symm hjne1)
  have hfinal0 : ∀ j < k0, j + 1 ∈ returnSet δ
      → δ * X δ < forcedPath δ j := by
    intro j hj hret
    obtain ⟨k', hk', hge, -⟩ := hret
    have hkk : k' = j := by omega
    rw [hkk] at hge
    have hjne : forcedPath δ j ≠ δ * X δ := by
      intro hjeq
      exact hguard j hj ⟨hjeq.ge, by rw [hjeq]; exact hδX1⟩
    exact lt_of_le_of_ne hge (fun h => hjne h.symm)
  -- No state at `δ` equals `1` (periodicity).
  have hs_ne_one : ∀ t, forcedPath δ t ≠ 1 := by
    intro t
    rw [forcedPath_eq_mod_period hδ hk0 t]
    have hj : t % (k0 + 1) < k0 + 1 := Nat.mod_lt _ (by omega)
    rcases eq_or_lt_of_le (by omega : t % (k0 + 1) ≤ k0)
      with hjeq | hjlt
    · rw [hjeq, hk0]
      exact ne_of_lt hδX1
    · exact forcedPath_ne_one_of_lt_of_pos hjlt
        (by rw [hk0]; exact hδXpos)
  -- Block hypotheses eventually hold at `δ'`.
  have hQ_ev : ∀ pair ∈ Finset.range r ×ˢ Finset.range (k0 + 1),
      ∀ᶠ δ' in 𝓝 δ,
        (pair.2 = k0
          → forcedPath δ' (pair.1 * (k0 + 1) + pair.2) < 1)
        ∧ (pair.2 < k0 →
          (forcedPath δ' (pair.1 * (k0 + 1) + pair.2)
              < δ' * X δ'
            ∨ 1 < forcedPath δ' (pair.1 * (k0 + 1) + pair.2))
          ∧ (pair.2 + 1 ∈ returnSet δ
            → δ' * X δ'
              < forcedPath δ' (pair.1 * (k0 + 1) + pair.2))) := by
    intro ⟨i, j⟩ hpair
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      at hpair
    obtain ⟨hi_r, hj_p⟩ := hpair
    have htend : Tendsto
        (fun δ' => forcedPath δ' (i * (k0 + 1) + j)) (𝓝 δ)
        (𝓝 (forcedPath δ j)) := by
      have h := tendsto_forcedPath_of_ne_one hδ
        (k := i * (k0 + 1) + j) (fun s _ => hs_ne_one s)
      have hlimval : forcedPath δ (i * (k0 + 1) + j)
          = forcedPath δ j := by
        rw [forcedPath_eq_mod_period hδ hk0]
        congr 1
        rw [add_comm, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hj_p]
      rwa [hlimval] at h
    rcases eq_or_lt_of_le (by omega : j ≤ k0) with hjeq | hjlt
    · have hev : ∀ᶠ δ' in 𝓝 δ,
          forcedPath δ' (i * (k0 + 1) + j) < 1 :=
        htend.eventually (Iio_mem_nhds (by
          rw [hjeq, hk0]; exact hδX1))
      filter_upwards [hev] with δ' h1
      exact ⟨fun _ => h1, fun hjlt' => by omega⟩
    · have hguard_ev : ∀ᶠ δ' in 𝓝 δ,
          forcedPath δ' (i * (k0 + 1) + j) < δ' * X δ'
            ∨ 1 < forcedPath δ' (i * (k0 + 1) + j) := by
        rcases hstrict0 j hjlt with h | h
        · have hdiff : Tendsto
              (fun δ' => forcedPath δ' (i * (k0 + 1) + j)
                - δ' * X δ') (𝓝 δ)
              (𝓝 (forcedPath δ j - δ * X δ)) :=
            htend.sub (tendsto_delta_mul_X_at hδ)
          have hev := hdiff.eventually
            (Iio_mem_nhds (by linarith :
              forcedPath δ j - δ * X δ < (0 : ℝ)))
          filter_upwards [hev] with δ' hδ'
          exact Or.inl (by linarith)
        · have hev := htend.eventually (Ioi_mem_nhds h)
          filter_upwards [hev] with δ' hδ'
          exact Or.inr hδ'
      have hfinal_ev : ∀ᶠ δ' in 𝓝 δ,
          j + 1 ∈ returnSet δ
            → δ' * X δ'
              < forcedPath δ' (i * (k0 + 1) + j) := by
        by_cases hret : j + 1 ∈ returnSet δ
        · have hdiff : Tendsto
              (fun δ' => forcedPath δ' (i * (k0 + 1) + j)
                - δ' * X δ') (𝓝 δ)
              (𝓝 (forcedPath δ j - δ * X δ)) :=
            htend.sub (tendsto_delta_mul_X_at hδ)
          have hev := hdiff.eventually
            (Ioi_mem_nhds (by
              have hfin := hfinal0 j hjlt hret
              linarith : (0 : ℝ)
                < forcedPath δ j - δ * X δ))
          filter_upwards [hev] with δ' hδ' _
          linarith
        · exact Eventually.of_forall
            (fun _ h => absurd h hret)
      filter_upwards [hguard_ev, hfinal_ev] with δ' hg hf
      exact ⟨fun hjeq => by omega, fun _ => ⟨hg, hf⟩⟩
  filter_upwards
    [(eventually_all_finset
      (Finset.range r ×ˢ Finset.range (k0 + 1))).2 hQ_ev]
    with δ' hQ'
  have hQ : ∀ i < r, ∀ j < k0 + 1,
      (j = k0 → forcedPath δ' (i * (k0 + 1) + j) < 1)
      ∧ (j < k0 →
        (forcedPath δ' (i * (k0 + 1) + j) < δ' * X δ'
          ∨ 1 < forcedPath δ' (i * (k0 + 1) + j))
        ∧ (j + 1 ∈ returnSet δ
          → δ' * X δ' < forcedPath δ' (i * (k0 + 1) + j))) := by
    intro i hi j hj
    exact hQ' ⟨i, j⟩ (Finset.mem_product.2
      ⟨Finset.mem_range.2 hi, Finset.mem_range.2 hj⟩)
  by_cases hstop : ∃ i < r,
      δ' * X δ' ≤ forcedPath δ' (i * (k0 + 1) + k0)
  · -- First stopping block end.
    obtain ⟨i₀, hi₀, hs₀⟩ := hstop
    have hex : ∃ i, i < r
        ∧ δ' * X δ' ≤ forcedPath δ' (i * (k0 + 1) + k0) :=
      ⟨i₀, hi₀, hs₀⟩
    set j : ℕ := Nat.find hex with hj_def
    obtain ⟨hjr, hjstop⟩ := Nat.find_spec hex
    have hjmin : ∀ i' < j,
        ¬ δ' * X δ' ≤ forcedPath δ' (i' * (k0 + 1) + k0) := by
      intro i' hi' hstop'
      exact Nat.find_min hex hi' ⟨by omega, hstop'⟩
    obtain ⟨S, hS_ret, hS_sum, hS_bound⟩ :=
      exists_shifted_return_finset (R := j + 1) (r := r)
        (by omega) hQ (fun i hi i' hi' =>
          hjmin i' (by omega))
    -- The extra return length `(j+1)(k₀+1)`.
    have hextra : (j + 1) * (k0 + 1) ∈ returnSet δ' := by
      refine ⟨j * (k0 + 1) + k0, by ring, hjstop, ?_⟩
      intro u hu
      apply forcedPath_not_mem_Ico_of_lt hQ _ _ hu
      · calc j * (k0 + 1) + k0
            < j * (k0 + 1) + (k0 + 1) := by omega
          _ = (j + 1) * (k0 + 1) := by ring
          _ ≤ r * (k0 + 1) := Nat.mul_le_mul_right _ hjr
      · intro i' hi'
        apply hjmin i'
        by_contra hge
        push_neg at hge
        have hle : j * (k0 + 1) + k0
            ≤ i' * (k0 + 1) + k0 :=
          Nat.add_le_add_right
            (Nat.mul_le_mul_right _ hge) k0
        omega
    have hnotmem : (j + 1) * (k0 + 1) ∉ S := by
      intro hmem
      have hbound := hS_bound _ hmem
      omega
    have hsum_insert :
        (∑ x ∈ insert ((j + 1) * (k0 + 1)) S, z ^ x)
          = P * ∑ i ∈ Finset.range (j + 1), q ^ i
            + q ^ (j + 1) := by
      rw [Finset.sum_insert hnotmem, hS_sum]
      have hpow : z ^ ((j + 1) * (k0 + 1)) = q ^ (j + 1) := by
        rw [hq_def, mul_comm (j + 1) (k0 + 1), pow_mul]
      rw [hpow, ← hP_def, ← hq_def]
      ring
    have hgt : 1 < P * ∑ i ∈ Finset.range (j + 1), q ^ i
        + q ^ (j + 1) :=
      one_lt_P_mul_geom_add_pow hPq hq0 hq1 j
    have hgt' : 1 < ∑ x ∈ insert ((j + 1) * (k0 + 1)) S, z ^ x := by
      rw [hsum_insert]
      exact hgt
    refine lt_of_lt_of_le hgt' ?_
    apply sum_pow_finset_returnSet_le_G hz0.le hz1
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact hextra
    · exact hS_ret x hx
  · -- No block end stops: `r` full repetitions.
    push_neg at hstop
    obtain ⟨S, hS_ret, hS_sum, -⟩ :=
      exists_shifted_return_finset (R := r) (r := r)
        le_rfl hQ (fun i hi i' hi' =>
          not_le.2 (hstop i' (by omega)))
    have hr' : 1 < ∑ x ∈ S, z ^ x := by
      rw [hS_sum, ← hP_def, ← hq_def]
      exact hr
    refine lt_of_lt_of_le hr' ?_
    exact sum_pow_finset_returnSet_le_G hz0.le hz1 hS_ret


/-- Left-continuity input, combined: for `δ` in the window
and `z ∈ (z*(δ), 1)`, `Gδ'(z) > 1` for all `δ'` near `δ`,
whether or not the forced path stops exactly at `δX`. -/
theorem eventually_one_lt_G {δ : ℝ} (hδ : δ ∈ window)
    {z : ℝ} (hz : zStar δ < z) (hz1 : z < 1) :
    ∀ᶠ δ' in 𝓝 δ, 1 < G δ' z := by
  by_cases hex : ∃ k, forcedPath δ k = δ * X δ
      ∧ ∀ j < k, forcedPath δ j ∉ Set.Ico (δ * X δ) 1
  · obtain ⟨k0, hk0, hguard⟩ := hex
    exact eventually_one_lt_G_of_stop_eq hδ hz hz1 hk0 hguard
  · exact eventually_one_lt_G_of_not_stop_eq hδ hz hz1 hex

/-- If `Gδ'(z) > 1` with `0 ≤ z < 1` in the window, then
`z*(δ') < z` (since `Gδ'(z*(δ')) = 1` and `Gδ'` is
strictly increasing, via `G_lt_one_of_lt_zStar`). -/
theorem zStar_lt_of_one_lt_G {δ z : ℝ} (hδ : δ ∈ window)
    (hz0 : 0 ≤ z) (_hz1 : z < 1) (hG : 1 < G δ z) :
    zStar δ < z := by
  by_contra hle
  push_neg at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq, (zStar_spec hδ).2] at hG
    exact lt_irrefl 1 hG
  · have h := G_lt_one_of_lt_zStar hδ hz0 hlt
    linarith

/-- Left continuity of `h` in the window: `h` is
non-decreasing, and for `z ∈ (z*(δ), 1)` close to `z*(δ)`,
eventually `Gδ'(z) > 1` for `δ' ↑ δ`, hence
`z*(δ') < z` and `h δ' > -log z`, close to `h δ` from
below. -/
theorem tendsto_h_left_cont {δ : ℝ} (hδ : δ ∈ window) :
    Tendsto h (𝓝[<] δ) (𝓝 (h δ)) := by
  obtain ⟨hzstar, -⟩ := zStar_spec hδ
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Choose `z ∈ (z*(δ), 1)` with `-log z > h δ - ε`.
  have hcont : Tendsto (fun z : ℝ => -Real.log z)
      (𝓝[>] (zStar δ)) (𝓝 (h δ)) := by
    unfold h
    exact ((Real.continuousAt_log hzstar.1.ne').neg).tendsto.mono_left
      nhdsWithin_le_nhds
  obtain ⟨z, hzlog, hz1, hzgt⟩ :=
    ((hcont.eventually
      (Ioi_mem_nhds (by linarith : h δ - ε < h δ))).and
      ((eventually_nhdsWithin_of_eventually_nhds
        (Iio_mem_nhds hzstar.2)).and
        self_mem_nhdsWithin)).exists
  have hz0 : 0 < z := lt_trans hzstar.1 hzgt
  have hwindow : ∀ᶠ δ' in 𝓝[<] δ, δ' ∈ window ∧ δ' < δ := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioi_mem_nhds hδ.1] with δ' hδ' hlt
    exact ⟨⟨hδ', lt_trans hlt hδ.2⟩, hlt⟩
  have hG_ev : ∀ᶠ δ' in 𝓝[<] δ, 1 < G δ' z :=
    (eventually_one_lt_G hδ hzgt hz1).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [hwindow, hG_ev] with δ' hδ'w hG'
  obtain ⟨hδ', hlt⟩ := hδ'w
  have hupper : h δ' ≤ h δ :=
    monotoneOn_h_window hδ' hδ hlt.le
  have hzstar_lt : zStar δ' < z :=
    zStar_lt_of_one_lt_G hδ' hz0.le hz1 hG'
  have hlower : h δ - ε < h δ' := by
    have hlog : Real.log (zStar δ') < Real.log z :=
      Real.log_lt_log (zStar_spec hδ').1.1 hzstar_lt
    unfold h at hzlog ⊢
    linarith
  rw [Real.dist_eq]
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- Continuity of `h` on the window: left continuity
(`tendsto_h_left_cont`, block repetition) and right
continuity (`tendsto_h_right_cont`, word counts) at every
point of the open window.  This is list item 9. -/
theorem continuousOn_h_window : ContinuousOn h window := by
  intro δ hδ
  rw [ContinuousWithinAt]
  unfold window
  rw [nhdsWithin_eq_nhds.2 (isOpen_Ioo.mem_nhds hδ)]
  exact continuousAt_iff_continuous_left'_right'.2
    ⟨tendsto_h_left_cont hδ, tendsto_h_right_cont hδ⟩

/-- Continuity of `dim` on the window, from continuity of
`h` and the stage 2 reduction. -/
theorem continuousOn_dim_window : ContinuousOn dim window :=
  continuousOn_dim_of_continuousOn_h continuousOn_h_window



/-! ## New result (formalisation target) -/

/-- Theorem 3.2(3) (behaviour along the golden curve).
New result of the paper (not found in the texts read): as `δ`
varies in the window, with base `β = 1/δ` and hole end `t(β)`
moving together, `δ ↦ dimH S` is strictly increasing and
continuous, with limit `0` at `1/φ` and limit `1` at `2/3`.
The same holds for `Tδ`. -/

theorem theorem_3_2_3_along_curve :
    StrictMonoOn dim window
      ∧ ContinuousOn dim window
      ∧ Tendsto dim (𝓝[>] (1 / φ)) (𝓝 0)
      ∧ Tendsto dim (𝓝[<] (2 / 3 : ℝ)) (𝓝 1) :=
  ⟨strictMonoOn_dim_window, continuousOn_dim_window,
    tendsto_dim_left, tendsto_dim_right⟩

end GoldenWindowProof
