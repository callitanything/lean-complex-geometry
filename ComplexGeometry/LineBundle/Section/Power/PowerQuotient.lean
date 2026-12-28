module

public import ComplexGeometry.LineBundle.Tensor.Iso
public import ComplexGeometry.Divisor.DefiningSection.DefiningDivision

/-!
# Successive division by powers of a section
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections}

def homPowerZeroIso (L : LineCocycle E X ι) (K : LineCocycle E X κ) :
    K.Iso ((L.power 0).homLine K) :=
  isoOfFactorEq _ _ (by
    intro x
    filter_upwards [] with y
    simp [homLine,power,tensor])

def homPowerSuccIso (L : LineCocycle E X ι) (K : LineCocycle E X κ) (n : ℕ) :
    (L.homLine ((L.power n).homLine K)).Iso ((L.power ((n+1 : ℕ) : ℤ)).homLine K) :=
  isoOfFactorEq _ _ (by
    intro x
    filter_upwards [] with y
    simp only [homLine,power,tensor,zpow_neg,zpow_one,zpow_natCast,pow_succ,mul_inv_rev,mul_assoc])

theorem dividesSection_powSection_zero (s : L.sections) (t : K.sections) :
    DividesSection (L.powSection s 0) t := by
  refine ⟨(L.homPowerZeroIso K).sectionsEquiv t,?_⟩
  apply Subtype.ext
  funext x
  rw [Hom.mapSections_apply, Iso.sectionsEquiv_apply, powSection_apply]
  change 1 * t.val x * s.val x ^ 0 = t.val x
  simp

theorem dividesSection_powSection_succ {n : ℕ}
    {u : (L.power n).Hom K} (hu : u.mapSections (L.powSection s n) = t)
    (h : DividesSection s u) : DividesSection (L.powSection s (n+1)) t := by
  obtain ⟨v,hv⟩ := h
  refine ⟨(L.homPowerSuccIso K n).sectionsEquiv v,?_⟩
  apply Subtype.ext
  funext x
  rw [← hu,Hom.mapSections_apply,Hom.mapSections_apply,
    Iso.sectionsEquiv_apply,powSection_apply,powSection_apply]
  have he : v.val x * s.val x = u.val x := congrArg
    (fun f : (L.power n).Hom K ↦ f.val x) hv
  change 1 * v.val x * s.val x ^ (n+1) = u.val x * s.val x ^ n
  rw [← he]
  ring

end LineCocycle

end ComplexGeometry
