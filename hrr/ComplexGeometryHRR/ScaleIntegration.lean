module

public import ComplexGeometryHRR.CompactIntegration
import Mathlib.Tactic.Positivity.Finset
public import AtiyahSinger.Topology.CompactManifoldPairing

@[expose] public section

/-! Scaling all local generators scales integration by the same integer. -/

noncomputable section
open CategoryTheory AtiyahSinger TopologicalSpace
namespace IndexInterop

variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [SecondCountableTopology M]
  (P Q : HomologicalOrientation n M) (m : ℤ)
  (h : ∀ x : M, P.localGenerator x 1 = m • Q.localGenerator x 1)

include h

theorem compact_class_scale (K : Compacts M) :
    compactRelativeFundamentalClass P K = m • compactRelativeFundamentalClass Q K := by
  apply (existsUnique_compactRelativeFundamentalClass P K).unique
  · exact compactRelativeFundamentalClass_restriction _ _
  intro x hx
  let f := (relativeSingularHomologyInclusion ℤ ((K : Set M)ᶜ) ({x}ᶜ)
    (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx)) n).hom
  exact (map_zsmul f m _).trans
    ((congrArg (m • ·) (compactRelativeFundamentalClass_restriction Q K x hx)).trans (h x).symm)

theorem rational_compact_class_scale (K : Compacts M) :
    rationalCompactRelativeFundamentalClass P K = m • rationalCompactRelativeFundamentalClass Q K := by
  unfold rationalCompactRelativeFundamentalClass
  rw [compact_class_scale P Q m h K]
  exact map_zsmul (relativeSingularHomologyRationalization ((K : Set M)ᶜ) n).hom _ _

theorem support_integral_scale (a : compactSupportCohomology ℚ M n) :
    compactSupportCohomologyIntegral P a = (m : ℚ) * compactSupportCohomologyIntegral Q a := by
  obtain ⟨K, b, rfl⟩ := compactSupportCohomology_exists_representative ℚ M n a
  rw [compactSupportCohomologyIntegral_eq_duality_augmentation,
    compactSupportCohomologyIntegral_eq_duality_augmentation, compactPoincareDuality_representative,
    compactPoincareDuality_representative]
  let f : singularHomology ℚ M 0 →ₗ[ℚ] ULift.{0} ℚ := ((TopCat.of M).singularHomology₀ε (singularCoefficient ℚ)).hom
  let g := relativeSingularCapProduct ℚ ((K : Set M)ᶜ) n 0 b
  change (f (g (rationalCompactRelativeFundamentalClass P K))).down =
    (m : ℚ) * (f (g (rationalCompactRelativeFundamentalClass Q K))).down
  rw [rational_compact_class_scale P Q m h, map_zsmul, map_zsmul]
  exact zsmul_eq_mul (f (g (rationalCompactRelativeFundamentalClass Q K))).down m

theorem manifold_integral_scale [CompactSpace M] (a : singularCohomology ℚ M n) :
    compactManifoldCohomologyIntegral P a = (m : ℚ) * compactManifoldCohomologyIntegral Q a :=
  support_integral_scale P Q m h ((compactSupportCohomologyIso ℚ M n).inv a)

end IndexInterop
