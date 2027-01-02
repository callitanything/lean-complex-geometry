module

public import ComplexGeometry.Sheaf.Period.Rational.RationalTubeEdge
public import ComplexGeometry.Fibration.Parallel.RegularRationalSections
import ComplexGeometry.Fibration.LocalProduct.RegularProducts
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis

/-!
# Realizing sections by cohomology classes on the inverse image
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open DirectImage
open ANNS.ChapterII.OrderedCech.Comparison ANNS.ChapterII.OrderedCech.TopologicalComparison

variable {E D : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
  {U V : Opens B}

variable [SecondCountableTopology X]

attribute [local instance] enough

/-- The edge map from rational singular cohomology to the sections of
the first higher direct image. -/
def rationalFirstEdge (U : Opens B) :
    RationalCohomology ↥(p ⁻¹' (U : Set B)) 1 →+
      rationalFirstSections (⟨p, hp.continuous⟩ : C(X, B)) U :=
  letI := FiniteDimensional.proper ℂ E
  letI := ChartedSpace.locallyCompactSpace E X
  letI := stronglyLocallyContractible_of_real_model E X
  tubeEdge (⟨p, hp.continuous⟩ : C(X, B))
    (CategoryTheory.injectiveResolution (GX (TopCat.of X) ℚ)) U

omit [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ, E) ∞ X]
  [IsManifold 𝓘(ℂ, D) ∞ B] [T2Space B] in
theorem rationalValues_firstEdge (U : Opens B)
    (α : RationalCohomology ↥(p ⁻¹' (U : Set B)) 1) :
    (rationalValues hp U (rationalFirstEdge hp U α)).val =
      restrictToFibers (⟨p, hp.continuous⟩ : C(X, B)) U 1 α := by
  let := FiniteDimensional.proper ℂ E
  let := ChartedSpace.locallyCompactSpace E X
  let := stronglyLocallyContractible_of_real_model E X
  exact rationalFiberValues_tubeEdge (⟨p, hp.continuous⟩ : C(X, B))
    (CategoryTheory.injectiveResolution (GX (TopCat.of X) ℚ)) U α

theorem surjective_rationalFirstEdge_of_planeCover [SecondCountableTopology U]
    (hpr : IsProperMap p) (hs : Surjective p)
    (hd : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))
    {a : U} (t : PlaneCover a) :
    Surjective (rationalFirstEdge hp U) := by
  let : CompactSpace ↥(p ⁻¹' {a.val}) :=
    isCompact_iff_compactSpace.mp (hpr.isCompact_preimage isCompact_singleton)
  let H := hasLocalProducts_tube hp hpr hs hd
  intro s
  have hm : (rationalValues hp U s).val ∈
      LinearMap.range (restrictToFibers (⟨p, hp.continuous⟩ : C(X, B)) U 1) := by
    rw [H.range_restrictToFibers t]
    exact (rationalValues hp U s).property
  obtain ⟨α, hα⟩ := hm
  refine ⟨α, (bijective_rationalValues hp hpr hs hd).1 ?_⟩
  apply Subtype.ext
  rw [rationalValues_firstEdge]
  exact hα

end ComplexGeometry
