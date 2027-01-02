module

import ComplexGeometry.Manifold.Modification.Descent
public import ComplexGeometry.Manifold.Modification.FiniteCenterModification

/-!
# Uniqueness of a modification target from the fibers of the projection
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace IsModificationOffFinite

variable {E X Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace E Y]
  [TopologicalSpace Z] [ChartedSpace E Z]

theorem of_equiv (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ Y) :
    IsModificationOffFinite E φ :=
  ⟨φ.contMDiff,φ.toHomeomorph.isProperMap,φ.surjective,
    ∅,φ.symm,finite_empty,fun x ↦ φ.symm.isLocalDiffeomorph x,
    fun y _ ↦ φ.apply_symm_apply y,fun x _ ↦ φ.symm_apply_apply x,
    by rw [compl_empty,image_univ]; exact φ.symm.surjective.denseRange⟩

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ Y] [T1Space Y]
  [IsManifold 𝓘(ℂ,E) ∞ Z] [T1Space Z] {p : X → Y} {q : X → Z}

theorem existsUnique_equiv (hp : IsModificationOffFinite E p) (hq : IsModificationOffFinite E q)
    (h : ∀ x x', p x = p x' ↔ q x = q x') :
    ∃! φ : Y ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ Z, ∀ x, φ (p x) = q x := by
  let := FiniteDimensional.completeSpace ℂ E
  obtain ⟨g,⟨hg,he⟩,_⟩ := hp.existsUnique_descend hq.holomorphic (fun x y ↦ (h x y).mp)
  obtain ⟨f,⟨hf,hd⟩,_⟩ := hq.existsUnique_descend hp.holomorphic (fun x y ↦ (h x y).mpr)
  have hl : LeftInverse f g := by
    intro y
    obtain ⟨x,rfl⟩ := hp.surjective y
    exact (congrArg f (congrFun he x)).trans (congrFun hd x)
  have hr : RightInverse f g := by
    intro z
    obtain ⟨x,rfl⟩ := hq.surjective z
    exact (congrArg g (congrFun hd x)).trans (congrFun he x)
  let φ : Y ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ Z :=
    { toEquiv := ⟨g,f,hl,hr⟩
      contMDiff_toFun := hg
      contMDiff_invFun := hf }
  refine ⟨φ,congrFun he,fun ψ hψ ↦ Diffeomorph.ext ?_⟩
  intro y
  obtain ⟨x,rfl⟩ := hp.surjective y
  exact (hψ x).trans (congrFun he x).symm

end IsModificationOffFinite

end ComplexGeometry
