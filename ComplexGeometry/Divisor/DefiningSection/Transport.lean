module

public import ComplexGeometry.Divisor.DefiningSection.Basic
import ComplexGeometry.LineBundle.Section.Differential.ProductDifferential
import ComplexGeometry.Algebra.AlternatingForm.CovectorChange

/-!
# Defining sections under a change of line bundle
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {H : LineCocycle E M ι}
  {x : M}
variable {κ : Type*} {L : LineCocycle E M κ} {s : H.sections} {Z : Set M}

theorem Iso.sectionsEquiv_zero_iff (e : H.Iso L) (s : H.sections) (x : M) :
    (e.sectionsEquiv s).val x = 0 ↔ s.val x = 0 := by
  rw [e.sectionsEquiv_apply]
  exact mul_eq_zero_iff_left (e.ne_zero x)

theorem Iso.sectionDifferential_at_zero (e : H.Iso L) (hs : s.val x = 0) :
    sectionDifferential (e.sectionsEquiv s) x = e.hom.val x • sectionDifferential s x := by
  apply LinearMap.ext
  intro v
  exact (sectionDifferential_mapSections e.hom s x v).trans (by
    rw [hs,zero_mul,add_zero]; rfl)

theorem IsDefiningSection.map_iso (hs : IsDefiningSection s Z) (e : H.Iso L) :
    IsDefiningSection (e.sectionsEquiv s) Z := by
  refine ⟨fun x ↦ (e.sectionsEquiv_zero_iff s x).trans (hs.zero_iff x), ?_⟩
  intro x hx
  have he := (e.sectionsEquiv_zero_iff s x).mp hx
  rw [e.sectionDifferential_at_zero he]
  exact surjective_smul_covector (hs.transverse x he) (e.ne_zero x)

end ComplexGeometry.LineCocycle
