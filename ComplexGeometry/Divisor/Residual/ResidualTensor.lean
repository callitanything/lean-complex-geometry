module

public import ComplexGeometry.Divisor.Arc.ArcOrderSum
public import ComplexGeometry.Divisor.Residual.ResidualDegree

/-!
# Moving a reduced component to the vanishing subdivisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E M ι κ ν : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ} {N : LineCocycle E M ν}

/-- Move a factor from the residual equation to the equation of the subdivisor. -/
def residualIso (K : LineCocycle E M κ) (N : LineCocycle E M ν) (L : LineCocycle E M ι) : (N.homLine (K.homLine L)).Iso ((K.tensor N).homLine L) :=
  isoOfFactorEq _ _ (by
    intro x
    filter_upwards [] with y
    simp only [homLine,tensor,power,zpow_neg,zpow_one,mul_inv_rev,mul_assoc])

theorem residualIso_apply (f : N.Hom (K.homLine L)) (x : M) :
    ((residualIso K N L).sectionsEquiv f).val x = f.val x := by
  rw [Iso.sectionsEquiv_apply]
  exact one_mul _

theorem residualIso_mapSections (f : N.Hom (K.homLine L)) (r : N.sections) (a : K.sections) :
    Hom.mapSections ((residualIso K N L).sectionsEquiv f) (K.tensorSections N a r) =
      Hom.mapSections (f.mapSections r) a := by
  apply Subtype.ext
  funext x
  rw [Hom.mapSections_apply,residualIso_apply,tensorSections_apply,Hom.mapSections_apply,
    Hom.mapSections_apply]
  ring

theorem exists_unit_factor (s : L.sections) :
    ∃ (e : (trivial E M).sections) (v : (trivial E M).Hom L),
      v.mapSections e = s ∧ ∀ x, e.val x ≠ 0 := by
  have h : (fun _ : M ↦ (1 : ℂ)) ∈ (trivial E M).sections :=
    (mem_trivial_sections_iff (E := E) (M := M)).mpr contMDiff_const
  refine ⟨⟨_,h⟩,⟨s.val,L.mem_hom_trivial_iff.mpr s.property⟩,?_,fun _ ↦ one_ne_zero⟩
  apply Subtype.ext
  funext x
  rw [Hom.mapSections_apply]
  exact mul_one _

end LineCocycle

end ComplexGeometry
