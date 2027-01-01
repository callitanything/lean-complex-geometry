module

public import ComplexGeometry.Manifold.Hermitian.Dolbeault
import ComplexGeometry.Sheaf.Comparison.ANNS.SmoothForm.Independence

/-! # Coordinate presentation of the Dolbeault class -/

public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open FormComparison ANNSComparison HermitianMetric
open scoped Manifold ContDiff ComplexConjugate TauCeti.ComplexManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [CompactSpace M] [T2Space M]
  {p q : ℕ}

local notation "𝐞" => modelCoordinates E

/-- The Dolbeault class computed in arbitrary linear coordinates on the model space. In particular
it does not depend on them. -/
theorem typedDolbeaultClass_eq_of_coordinates {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
    (φ : LinearMap.ker (typedDelBar E M p q))
    (c : NonnegativeCohomology.cycles ((trivialData E M e).dbar ⊤ p) q)
    (h : formEquiv e p q c.val = φ.val) :
    typedDolbeaultClass E M p q φ = scalarDolbeaultEquiv E M e p q
      (NonnegativeCohomology.classOf _ (fun _ v ↦ (trivialData E M e).dbar_square v) q c) := by
  refine scalarDolbeaultEquiv_relabel 𝐞 e _ c ((formEquiv e p q).injective ?_)
  refine Eq.trans ?_ h.symm
  refine Eq.trans ?_ ((formEquiv 𝐞 p q).apply_symm_apply φ.val)
  exact Subtype.ext (Subtype.ext (funext fun x ↦ value_relabel 𝐞 e _ (x := x) trivial))

end ComplexGeometry
