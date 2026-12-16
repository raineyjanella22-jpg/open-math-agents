import FormalConjectures.Arxiv.«2303.01089».FurstenbergTimesPTimesQ

/-
# Reduction of Furstenberg's times p, times q conjecture via Lebesgue decomposition

Furstenberg's `×p, ×q` conjecture (`Arxiv.id2303_01089.conjecture_1_3`) asserts that Lebesgue
measure is the unique atomless Borel probability measure on `𝕋 = UnitAddCircle` invariant under
both `T_p` and `T_q` for multiplicatively independent integers `p, q ≥ 2`.

This reduction decomposes any `T_p, T_q`-invariant Borel probability measure `μ` via its Lebesgue
decomposition `μ = μ.singularPart volume + volume.withDensity (μ.rnDeriv volume)` into its
singular and absolutely continuous parts with respect to Lebesgue measure. Using `T_p`-invariance
of Lebesgue measure (via Haar uniqueness) and preservation of singularity under `T_p`, both
components are individually `T_p`- and `T_q`-invariant.

- `H1` isolates the classical ergodicity consequence for absolutely continuous `T_p`-invariant
  finite measures (`ν ≪ volume` and `T_p`-invariant implies `ν = ν Set.univ • volume`).
- `H2` isolates the open singular-measure core: no atomless Borel probability measure on `𝕋`
  singular with respect to Lebesgue measure can be both `T_p`- and `T_q`-invariant for
  multiplicatively independent `p, q ≥ 2`.
-/

namespace OMA.R_Arxiv_id2303_01089_conjecture_1_3_R2

open MeasureTheory UnitAddCircle
open scoped ENNReal Pointwise
open Nat (MultiplicativelyIndependent)

private lemma Tn_surjective {p : ℕ} (hp : p ≠ 0) :
    Function.Surjective (Arxiv.id2303_01089.Tn p) := by
  intro y
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective y
  refine ⟨((r / (p : ℝ) : ℝ) : UnitAddCircle), ?_⟩
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  change p • ((r / (p : ℝ) : ℝ) : UnitAddCircle) = (r : UnitAddCircle)
  rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hpR]

private lemma measurePreserving_Tn_volume {p : ℕ} (hp : p ≠ 0) :
    MeasurePreserving (Arxiv.id2303_01089.Tn p)
      (volume : Measure UnitAddCircle) (volume : Measure UnitAddCircle) := by
  have hmeas : Measurable (Arxiv.id2303_01089.Tn p) :=
    (Arxiv.id2303_01089.Tn_continuous p).measurable
  refine ⟨hmeas, ?_⟩
  set ν : Measure UnitAddCircle := Measure.map (Arxiv.id2303_01089.Tn p) volume
  have hfin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, UnitAddCircle.measure_univ]
    exact ENNReal.one_lt_top
  have hinv : Measure.IsAddLeftInvariant ν := by
    refine ⟨fun a => ?_⟩
    obtain ⟨b, hb⟩ := Tn_surjective hp a
    have hcomp : (a + ·) ∘ Arxiv.id2303_01089.Tn p = Arxiv.id2303_01089.Tn p ∘ (b + ·) := by
      ext x
      change p • b = a at hb
      change a + p • x = p • (b + x)
      rw [smul_add, hb]
    change Measure.map (a + ·) (Measure.map (Arxiv.id2303_01089.Tn p) volume) =
      Measure.map (Arxiv.id2303_01089.Tn p) volume
    rw [Measure.map_map (measurable_const_add a) hmeas, hcomp,
      ← Measure.map_map hmeas (measurable_const_add b),
      Measure.IsAddLeftInvariant.map_add_left_eq_self]
  have hsmul : ν = Measure.addHaarScalarFactor ν volume • (volume : Measure UnitAddCircle) :=
    Measure.isAddLeftInvariant_eq_smul ν volume
  have hc : (Measure.addHaarScalarFactor ν volume : ℝ≥0∞) = 1 := by
    have h1 : ν Set.univ = 1 := by
      rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, UnitAddCircle.measure_univ]
    have h2 : ν Set.univ = Measure.addHaarScalarFactor ν volume := by
      conv_lhs => rw [hsmul]
      simp
    exact h2.symm.trans h1
  rw [hsmul, ENNReal.smul_def, hc, one_smul]

private lemma mutuallySingular_map_Tn {p : ℕ} {μs : Measure UnitAddCircle}
    (hsing : μs ⟂ₘ (volume : Measure UnitAddCircle)) :
    Measure.map (Arxiv.id2303_01089.Tn p) μs ⟂ₘ (volume : Measure UnitAddCircle) := by
  have hmeas : Measurable (Arxiv.id2303_01089.Tn p) :=
    (Arxiv.id2303_01089.Tn_continuous p).measurable
  obtain ⟨S, hS_meas, hμsS, hvolSc⟩ := hsing
  let B : Set UnitAddCircle := Sᶜ
  have hB_meas : MeasurableSet B := hS_meas.compl
  have hvolB : volume B = 0 := hvolSc
  let A : Set ℝ := ((↑) : ℝ → UnitAddCircle) ⁻¹' B ∩ Set.Ioc (0 : ℝ) 1
  have hvolA : volume A = 0 := by
    have hproj := AddCircle.add_projection_respects_measure (T := (1 : ℝ)) 0 hB_meas
    simpa [A, zero_add, hvolB] using hproj.symm
  let img : Set ℝ := (p : ℝ) • A
  have hvolImg : volume img = 0 := by
    rw [Measure.addHaar_smul, hvolA, mul_zero]
  obtain ⟨T, himgT, hT_meas, hvolT⟩ := exists_measurable_superset_of_null hvolImg
  let B' : Set UnitAddCircle :=
    ⋃ k : ℤ, (AddCircle.measurableEquivIoc (1 : ℝ) (k : ℝ)) ⁻¹' (Subtype.val ⁻¹' T)
  have hB'_meas : MeasurableSet B' := by
    refine MeasurableSet.iUnion fun k => ?_
    exact (AddCircle.measurableEquivIoc (1 : ℝ) (k : ℝ)).measurable
      (hT_meas.preimage measurable_subtype_coe)
  have hvolB' : volume B' = 0 := by
    refine measure_iUnion_null fun k => ?_
    have hmp := AddCircle.measurePreserving_equivIoc (T := (1 : ℝ)) (a := (k : ℝ))
    have hpre_meas : MeasurableSet (Subtype.val ⁻¹' T : Set (Set.Ioc (k : ℝ) ((k : ℝ) + 1))) :=
      hT_meas.preimage measurable_subtype_coe
    change volume ((AddCircle.equivIoc (1 : ℝ) (k : ℝ)) ⁻¹' (Subtype.val ⁻¹' T)) = 0
    rw [hmp.measure_preimage hpre_meas.nullMeasurableSet]
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs => measurableSet_Ioc.subtype_image hs) _ hpre_meas]
    exact measure_mono_null (Set.image_preimage_subset Subtype.val T) hvolT
  have hsub : Arxiv.id2303_01089.Tn p '' B ⊆ B' := by
    rintro y ⟨x, hxB, rfl⟩
    let r : Set.Ioc (0 : ℝ) (0 + 1) := AddCircle.equivIoc (1 : ℝ) 0 x
    have hr_coe : (r.1 : UnitAddCircle) = x :=
      AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := (0 : ℝ)) (y := x)
    have hrA : r.1 ∈ A := by
      refine ⟨?_, ?_⟩
      · simpa [Set.mem_preimage, hr_coe] using hxB
      · simpa [zero_add] using r.2
    have hprT : (p : ℝ) * r.1 ∈ T := himgT ⟨r.1, hrA, rfl⟩
    let k : ℤ := ⌈(p : ℝ) * r.1⌉ - 1
    have hkz : (p : ℝ) * r.1 ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1) := by
      refine ⟨?_, ?_⟩
      · simp only [k, Int.cast_sub, Int.cast_one]
        linarith [Int.ceil_lt_add_one ((p : ℝ) * r.1)]
      · simp only [k, Int.cast_sub, Int.cast_one, sub_add_cancel]
        exact Int.le_ceil ((p : ℝ) * r.1)
    have hmk : (((p : ℝ) * r.1 : ℝ) : UnitAddCircle) = Arxiv.id2303_01089.Tn p x := by
      change (((p : ℝ) * r.1 : ℝ) : UnitAddCircle) = p • x
      rw [← hr_coe, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    change ((AddCircle.equivIoc (1 : ℝ) (k : ℝ) (Arxiv.id2303_01089.Tn p x) :
      Set.Ioc (k : ℝ) ((k : ℝ) + 1)) : ℝ) ∈ T
    rw [← hmk, AddCircle.equivIoc_coe_eq hkz]
    exact hprT
  refine ⟨B'ᶜ, hB'_meas.compl, ?_, ?_⟩
  · rw [Measure.map_apply hmeas hB'_meas.compl]
    have hpre : Arxiv.id2303_01089.Tn p ⁻¹' B'ᶜ ⊆ S := by
      intro x hx
      by_contra hxS
      have hxB : x ∈ B := hxS
      exact hx (hsub ⟨x, hxB, rfl⟩)
    exact measure_mono_null hpre hμsS
  · simpa [compl_compl] using hvolB'

private lemma singularPart_and_ac_measurePreserving {p : ℕ} (hp : p ≠ 0)
    {μ : Measure UnitAddCircle} [IsFiniteMeasure μ]
    (hmup : MeasurePreserving (Arxiv.id2303_01089.Tn p) μ μ) :
    MeasurePreserving (Arxiv.id2303_01089.Tn p)
      (μ.singularPart volume) (μ.singularPart volume) ∧
    MeasurePreserving (Arxiv.id2303_01089.Tn p)
      (volume.withDensity (μ.rnDeriv volume)) (volume.withDensity (μ.rnDeriv volume)) := by
  have hmeas : Measurable (Arxiv.id2303_01089.Tn p) :=
    (Arxiv.id2303_01089.Tn_continuous p).measurable
  have hvol_mp := measurePreserving_Tn_volume hp
  let μs : Measure UnitAddCircle := μ.singularPart volume
  let μac : Measure UnitAddCircle := volume.withDensity (μ.rnDeriv volume)
  have hdec : μ = μs + μac := Measure.haveLebesgueDecomposition_add μ volume
  have hmap_add : μ = Measure.map (Arxiv.id2303_01089.Tn p) μs +
      Measure.map (Arxiv.id2303_01089.Tn p) μac := by
    conv_lhs => rw [← hmup.map_eq, hdec]
    exact Measure.map_add _ _ hmeas
  have hmap_s : Measure.map (Arxiv.id2303_01089.Tn p) μs ⟂ₘ volume :=
    mutuallySingular_map_Tn (Measure.mutuallySingular_singularPart μ volume)
  have hmap_ac : Measure.AbsolutelyContinuous (Measure.map (Arxiv.id2303_01089.Tn p) μac) volume := by
    rw [← hvol_mp.map_eq]
    exact (withDensity_absolutelyContinuous volume (μ.rnDeriv volume)).map hmeas
  have hfin_ac : IsFiniteMeasure μac :=
    isFiniteMeasure_of_le μ (Measure.withDensity_rnDeriv_le μ volume)
  have hfin_map_ac : IsFiniteMeasure (Measure.map (Arxiv.id2303_01089.Tn p) μac) := by
    refine ⟨?_⟩
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ]
    exact measure_lt_top μac Set.univ
  have hmap_ac_wd : volume.withDensity
      ((Measure.map (Arxiv.id2303_01089.Tn p) μac).rnDeriv volume) =
      Measure.map (Arxiv.id2303_01089.Tn p) μac :=
    Measure.withDensity_rnDeriv_eq _ volume hmap_ac
  have hdec2 : μ = Measure.map (Arxiv.id2303_01089.Tn p) μs +
      volume.withDensity ((Measure.map (Arxiv.id2303_01089.Tn p) μac).rnDeriv volume) := by
    rw [hmap_ac_wd]
    exact hmap_add
  have hs_eq : Measure.map (Arxiv.id2303_01089.Tn p) μs = μs :=
    Measure.eq_singularPart (Measure.measurable_rnDeriv _ _) hmap_s hdec2
  have hac_eq : Measure.map (Arxiv.id2303_01089.Tn p) μac = μac := by
    rw [← hmap_ac_wd]
    exact Measure.eq_withDensity_rnDeriv (Measure.measurable_rnDeriv _ _) hmap_s hdec2
  exact ⟨⟨hmeas, hs_eq⟩, ⟨hmeas, hac_eq⟩⟩

private lemma isAtomLess_smul_singularPart
    {μ : Measure UnitAddCircle} [IsFiniteMeasure μ]
    [Arxiv.id2303_01089.MeasureTheory.IsAtomLess μ]
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) :
    Arxiv.id2303_01089.MeasureTheory.IsAtomLess (c • μ.singularPart volume) := by
  refine ⟨fun A hA hAtom => ?_⟩
  obtain ⟨S, hS_meas, hμsS, hvolSc⟩ := Measure.mutuallySingular_singularPart μ volume
  have hrestr : μ.singularPart volume = μ.restrict Sᶜ :=
    Measure.singularPart_eq_restrict (by simpa [compl_compl] using hμsS) hvolSc
  let A' : Set UnitAddCircle := A ∩ Sᶜ
  have hA'_meas : MeasurableSet A' := hA.inter hS_meas.compl
  have hμs_eq : ∀ E ⊆ A', MeasurableSet E → μ.singularPart volume E = μ E := by
    intro E hE hE_meas
    rw [hrestr, Measure.restrict_apply hE_meas,
      Set.inter_eq_left.mpr (hE.trans Set.inter_subset_right)]
  have hμsA' : μ.singularPart volume A' = μ.singularPart volume A := by
    have h1 : μ.singularPart volume (A ∩ S) = 0 :=
      measure_mono_null Set.inter_subset_right hμsS
    have hsplit := measure_inter_add_sdiff (μ := μ.singularPart volume) A hS_meas
    rw [h1, zero_add] at hsplit
    simpa [A', Set.sdiff_eq] using hsplit
  have hpos : 0 < μ A' := by
    rw [← hμs_eq A' Set.Subset.rfl hA'_meas, hμsA']
    by_contra hle
    have h0 : μ.singularPart volume A = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
    have hν0 : (c • μ.singularPart volume) A = 0 := by simp [h0]
    exact lt_irrefl 0 (hν0 ▸ hAtom.1)
  refine Arxiv.id2303_01089.MeasureTheory.IsAtomLess.NoAtoms (μ := μ) A' hA'_meas ⟨hpos, ?_⟩
  intro B hBA' hB_meas
  have hBA : B ⊆ A := hBA'.trans Set.inter_subset_left
  rcases hAtom.2 B hBA hB_meas with hB0 | hBAeq
  · left
    rw [← hμs_eq B hBA' hB_meas]
    have hmul : c * μ.singularPart volume B = 0 := by simpa using hB0
    exact (mul_eq_zero.mp hmul).resolve_left hc0
  · right
    rw [← hμs_eq B hBA' hB_meas, ← hμs_eq A' Set.Subset.rfl hA'_meas, hμsA']
    have hmul : c * μ.singularPart volume B = c * μ.singularPart volume A := by simpa using hBAeq
    exact (ENNReal.mul_right_inj hc0 hctop).mp hmul

/-- Every finite Borel measure on `𝕋` that is absolutely continuous with respect to Lebesgue
measure and `T_p`-invariant (for `p ≥ 2`) is a scalar multiple of Lebesgue measure. -/
def H1 : Prop :=
  ∀ {p : ℕ}, 2 ≤ p →
    ∀ (ν : Measure UnitAddCircle) [IsFiniteMeasure ν],
      Measure.AbsolutelyContinuous ν volume →
      MeasurePreserving (Arxiv.id2303_01089.Tn p) ν ν →
      ν = ν Set.univ • volume

/-- No atomless Borel probability measure on `𝕋` that is mutually singular with respect to
Lebesgue measure can be invariant under both `T_p` and `T_q` for multiplicatively independent
integers `p, q ≥ 2`. -/
def H2 : Prop :=
  ∀ {p q : ℕ}, 2 ≤ p → 2 ≤ q → MultiplicativelyIndependent p q →
    ∀ (ν : Measure UnitAddCircle) [IsProbabilityMeasure ν]
      [Arxiv.id2303_01089.MeasureTheory.IsAtomLess ν],
      ν ⟂ₘ volume →
      MeasurePreserving (Arxiv.id2303_01089.Tn p) ν ν →
      MeasurePreserving (Arxiv.id2303_01089.Tn q) ν ν →
      False

theorem main :
    H1 → H2 → type_of% @Arxiv.id2303_01089.conjecture_1_3 := by
  intro h1 h2 p q hp hq hpq μ _ _ hmup hmuq
  have hp0 : p ≠ 0 := by omega
  have hq0 : q ≠ 0 := by omega
  have hmp_p := singularPart_and_ac_measurePreserving hp0 hmup
  have hmp_q := singularPart_and_ac_measurePreserving hq0 hmuq
  have hs_zero : μ.singularPart volume = 0 := by
    by_contra hs_ne
    have hs_univ_ne0 : μ.singularPart volume Set.univ ≠ 0 :=
      mt Measure.measure_univ_eq_zero.mp hs_ne
    have hs_univ_ne_top : μ.singularPart volume Set.univ ≠ ⊤ :=
      (lt_of_le_of_lt (Measure.singularPart_le μ volume Set.univ) (measure_lt_top μ Set.univ)).ne
    let c : ℝ≥0∞ := (μ.singularPart volume Set.univ)⁻¹
    have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr hs_univ_ne_top
    have hctop : c ≠ ⊤ := ENNReal.inv_ne_top.mpr hs_univ_ne0
    let ν : Measure UnitAddCircle := c • μ.singularPart volume
    have hν_prob : IsProbabilityMeasure ν := by
      refine ⟨?_⟩
      change c * μ.singularPart volume Set.univ = 1
      exact ENNReal.inv_mul_cancel hs_univ_ne0 hs_univ_ne_top
    have hν_atomless : Arxiv.id2303_01089.MeasureTheory.IsAtomLess ν :=
      isAtomLess_smul_singularPart hc0 hctop
    have hν_sing : ν ⟂ₘ volume := by
      obtain ⟨S, hS_meas, hμsS, hvolSc⟩ := Measure.mutuallySingular_singularPart μ volume
      exact ⟨S, hS_meas, by simp [ν, hμsS], hvolSc⟩
    have hν_p : MeasurePreserving (Arxiv.id2303_01089.Tn p) ν ν := by
      refine ⟨(Arxiv.id2303_01089.Tn_continuous p).measurable, ?_⟩
      change Measure.map (Arxiv.id2303_01089.Tn p) (c • μ.singularPart volume) =
        c • μ.singularPart volume
      rw [Measure.map_smul, hmp_p.1.map_eq]
    have hν_q : MeasurePreserving (Arxiv.id2303_01089.Tn q) ν ν := by
      refine ⟨(Arxiv.id2303_01089.Tn_continuous q).measurable, ?_⟩
      change Measure.map (Arxiv.id2303_01089.Tn q) (c • μ.singularPart volume) =
        c • μ.singularPart volume
      rw [Measure.map_smul, hmp_q.1.map_eq]
    exact @h2 p q hp hq hpq ν hν_prob hν_atomless hν_sing hν_p hν_q
  have hμ_ac : Measure.AbsolutelyContinuous μ volume := (Measure.singularPart_eq_zero μ volume).mp hs_zero
  have hμ_eq := h1 hp μ hμ_ac hmup
  simpa [measure_univ] using hμ_eq

end OMA.R_Arxiv_id2303_01089_conjecture_1_3_R2
