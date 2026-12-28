module

public import ComplexGeometry.Topology.Orientation.Curve.CircleSplitting
public import ComplexGeometry.Topology.Orientation.Product.SphereSuspension

/-!
# The equator for the basis one, i
-/

@[expose] public noncomputable section

open AlgebraicTopology Metric TauCeti Module NormedSpace

namespace ComplexGeometry.Singular

theorem equator_apply_of_coe_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : sphere (0 : E) 1} {x : ({p}ᶜ ∩ {-p}ᶜ : Set (sphere (0 : E) 1))}
    {a : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1} (h : x.val.val = a.val.val) :
    equatorHomotopyEquiv p x = a := by
  refine Subtype.ext (Subtype.ext ?_)
  rw [coe_equatorHomotopyEquiv_apply]
  rw [h, Submodule.starProjection_eq_self_iff.mpr a.val.property]
  exact normalize_eq_self_of_norm_eq_one ((Submodule.norm_coe _).trans (norm_eq_of_mem_sphere a))

abbrev equatorBasis := Complex.orthonormalBasisOneI.orthogonalLast

abbrev equatorOne : sphere (0 : (ℝ ∙ (Complex.orthonormalBasisOneI (Fin.last 1)))ᗮ) 1 :=
  ⟨equatorBasis 0, by simp⟩

theorem equatorOne_val : equatorOne.val.val = 1 := by
  change (Complex.orthonormalBasisOneI.orthogonalLast 0 : ℂ) = 1
  rw [OrthonormalBasis.coe_orthogonalLast_apply, Complex.coe_orthonormalBasisOneI]
  rfl

theorem equator_apply_one :
    equatorHomotopyEquiv (E := ℂ) northPole ⟨1, one_mem_equatorialArcs⟩ = equatorOne :=
  equator_apply_of_coe_eq equatorOne_val.symm

theorem equator_apply_neg_one :
    equatorHomotopyEquiv (E := ℂ) northPole ⟨-1, neg_one_mem_equatorialArcs⟩ = -equatorOne :=
  equator_apply_of_coe_eq (congrArg Neg.neg equatorOne_val.symm)

end ComplexGeometry.Singular
