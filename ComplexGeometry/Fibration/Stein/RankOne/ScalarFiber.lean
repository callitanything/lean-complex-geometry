module

public import ComplexGeometry.Fibration.Stein.RankOne.ScalarSlice
import ComplexGeometry.Fibration.Stein.ComponentCoordinate
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# A whole fiber as an open subspace of a scalar level
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.FiberComponentSpace.ScalarSlice

open Module Topology

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
variable {p : X → B} (D : ScalarSlice E p)
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

theorem locallyConnectedSpace (x : D.domain) : LocallyConnectedSpace ↥(p ⁻¹' {p x.val}) := by
  let P := p ⁻¹' {p x.val}
  let F := D.coord ⁻¹' {D.coord x}
  let u : P → D.domain := fun y ↦ ⟨y.val,D.saturated x y x.property y.property⟩
  let j : P → F := fun y ↦ ⟨u y,D.factor x (u y) y.property⟩
  have hj : IsEmbedding j := by
    apply IsEmbedding.subtypeVal.of_comp_iff.mp
    apply D.domain.isOpenEmbedding'.isEmbedding.of_comp_iff.mp
    exact IsEmbedding.subtypeVal
  have he : range j = {y : F | p y.val.val = p x.val} := by
    ext y
    exact ⟨by rintro ⟨z,rfl⟩; exact z.property,
      fun hy ↦ ⟨⟨y.val.val,hy⟩,Subtype.ext (Subtype.ext rfl)⟩⟩
  let := locallyConnectedSpace_fiber D.holomorphic (D.coord x)
  exact (show IsOpenEmbedding j from ⟨hj,he.symm ▸ D.isOpen_fiber_in_level x⟩).locallyConnectedSpace

theorem exists_neighborhood (x : D.domain) :
    ∃ N : Set X, IsOpen N ∧ p ⁻¹' {p x.val} ⊆ N ∧ N ⊆ D.domain ∧
      ∀ y : D.domain, y.val ∈ N → D.coord y = D.coord x → p y.val = p x.val := by
  obtain ⟨A,hA,hE⟩ := isOpen_induced_iff.mp (D.isOpen_fiber_in_level x)
  refine ⟨Subtype.val '' A,D.domain.isOpenEmbedding'.isOpenMap _ hA,?_,?_,?_⟩
  · intro y hy
    let v : D.domain := ⟨y,D.saturated _ _ x.property hy⟩
    have h : D.coord v = D.coord x := D.factor x v hy
    refine ⟨v,?_,rfl⟩
    exact hE.symm.subset (show (⟨v,h⟩ : ↥(D.coord ⁻¹' {D.coord x})) ∈
      {z | p z.val.val = p x.val} from hy)
  · rintro _ ⟨z,_,rfl⟩
    exact z.property
  · intro y hy h
    obtain ⟨z,hz,he⟩ := hy
    have : z = y := Subtype.ext he
    subst z
    exact hE.subset (show (⟨y,h⟩ : ↥(D.coord ⁻¹' {D.coord x})) ∈ Subtype.val ⁻¹' A from hz)

end ComplexGeometry.FiberComponentSpace.ScalarSlice
