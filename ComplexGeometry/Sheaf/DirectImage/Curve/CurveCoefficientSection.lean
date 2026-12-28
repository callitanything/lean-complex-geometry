module

public import ComplexGeometry.Sheaf.Coefficient.Map.LocalCoefficientLift
public import ComplexGeometry.Curve.Topology.CurveHomology
public import ComplexGeometry.Fibration.RegularFibre.FibreHypersurface

/-!
# Coefficient sections for maps onto curves with connected regular fibres
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage

variable {E : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X] [CompactSpace X] [T2Space X] [ConnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [Nontrivial B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

variable {P : Type} [AddCommGroup P] (J : InjectiveResolution (GX (TopCat.of X) P))

include hs hc

theorem LocallyFromCoefficients.existsUnique_section_curve
    {k : P →+ ℂ} (hi : Injective k) (hr : ∀ g, (k g).im = 0)
    {x : holomorphicCohomology E X 1}
    (h : LocallyFromCoefficients (⟨p, hp.continuous⟩ : C(X, B)) k x) :
    ∃! s : S (constantImage (⟨p, hp.continuous⟩ : C(X, B)) P 1).obj ⊤,
      ∀ b : B, holomorphicRestriction E (p ⁻¹' {b}) 1 x =
        Sheaf.H.map (constantToRestrictions E (p ⁻¹' {b}) k) 1
          (constantValue (⟨p, hp.continuous⟩ : C(X, B)) J hp.continuous.isProperMap
            b (U := ⊤) trivial s) := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  have hz (b : B) : IsAnalyticHypersurface E (p ⁻¹' {b}) := by
    apply isAnalyticHypersurface_fibre hp
    obtain ⟨a, ha⟩ := exists_ne b
    obtain ⟨y, hy⟩ := hs a
    exact ⟨y, hy ▸ ha⟩
  have hconn (b : B) : IsPreconnected (p ⁻¹' {b}) :=
    (isConnected_fibre_curve hp hs hc hp.continuous.isProperMap b).isPreconnected
  exact h.existsUnique_section hp.continuous.isProperMap J hz hconn hi hr

end ComplexGeometry
