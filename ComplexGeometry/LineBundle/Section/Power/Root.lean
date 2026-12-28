module

public import ComplexGeometry.LineBundle.Section.Ratio

/-!
# Roots of sections with zeros

A section has an n-th root if its line and its section can be
presented simultaneously as n-th powers. This does not choose
a root in every fibre independently.
-/

public section

open Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {s : L.sections} {n m : ℕ}

/-- Divisibility of an effective divisor presented by a section.
Point-indexed representatives allow root lines on any atlas. -/
@[expose]
def HasSectionRoot (L : LineCocycle E M ι) (s : L.sections) (n : ℕ) : Prop :=
  ∃ (R : LineCocycle E M M) (a : R.sections) (e : (R.power n).Iso L),
    e.sectionsEquiv (R.powSection a n) = s

theorem hasSectionRoot_of_presentation {a : K.sections} (e : (K.power n).Iso L)
    (he : e.sectionsEquiv (K.powSection a n) = s) : L.HasSectionRoot s n := by
  let a' := K.centeredIso.symm.sectionsEquiv a
  let e' := (K.centeredIso.power n).trans e
  refine ⟨K.centered, a', e', ?_⟩
  apply Subtype.ext
  funext x
  have hh := congrFun (congrArg Subtype.val he) x
  simp only [Iso.sectionsEquiv_apply, powSection_apply] at hh ⊢
  change (e.hom.val x * (K.centeredIso.hom.val x ^ (n : ℤ))) *
    (K.centeredIso.symm.hom.val x * a.val x) ^ n = s.val x
  simpa [centeredIso_apply, Iso.symm, zpow_natCast] using hh

theorem hasSectionRoot_powSection (s : L.sections) (n : ℕ) :
    (L.power n).HasSectionRoot (L.powSection s n) n := by
  exact hasSectionRoot_of_presentation (a := s) (Iso.refl (L.power n)) (by
    apply Subtype.ext
    funext x
    simp [Iso.sectionsEquiv_apply, Iso.refl])

theorem HasSectionRoot.of_dvd (h : L.HasSectionRoot s n) (hd : m ∣ n) :
    L.HasSectionRoot s m := by
  obtain ⟨d, rfl⟩ := hd
  obtain ⟨R, a, e, he⟩ := h
  let q : ((R.power d).power m).Iso (R.power (m * d)) :=
    isoOfFactorEq _ _ (by
      intro x
      filter_upwards [] with y
      change (R.factor (R.indexAt y) (R.indexAt x) y ^ (d : ℤ)) ^ (m : ℤ) =
        R.factor (R.indexAt y) (R.indexAt x) y ^ ((m * d : ℕ) : ℤ)
      simp only [zpow_natCast, ← pow_mul, Nat.mul_comm])
  refine ⟨R.power d, R.powSection a d, q.trans e, ?_⟩
  apply Subtype.ext
  funext x
  have hh := congrFun (congrArg Subtype.val he) x
  simp only [Iso.sectionsEquiv_apply, powSection_apply] at hh ⊢
  change (e.hom.val x * 1) * (a.val x ^ d) ^ m = s.val x
  rw [← pow_mul, Nat.mul_comm d m]
  simpa only [mul_one] using hh

theorem HasSectionRoot.iso (h : L.HasSectionRoot s n) (e : L.Iso K) :
    K.HasSectionRoot (e.sectionsEquiv s) n := by
  obtain ⟨R, a, j, hj⟩ := h
  refine ⟨R, a, j.trans e, ?_⟩
  apply Subtype.ext
  funext x
  have hh := congrFun (congrArg Subtype.val hj) x
  simp only [Iso.sectionsEquiv_apply, Iso.trans_hom_apply] at hh ⊢
  rw [← hh]
  ring

theorem HasSectionRoot.pullback (h : L.HasSectionRoot s n)
    {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace X] [ChartedSpace F X] {p : X → M}
    (hp : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ p) :
    (L.pullback hp).HasSectionRoot (L.pullbackSections hp s) n := by
  obtain ⟨R, a, j, hj⟩ := h
  let j' : ((R.pullback hp).power n).Iso (L.pullback hp) := j.pullback hp
  apply hasSectionRoot_of_presentation (a := R.pullbackSections hp a) j'
  apply Subtype.ext
  funext x
  have hh := congrFun (congrArg Subtype.val hj) (p x)
  change j.hom.val (p x) * a.val (p x) ^ n = s.val (p x)
  simpa [Iso.sectionsEquiv_apply, powSection_apply] using hh

end ComplexGeometry.LineCocycle
