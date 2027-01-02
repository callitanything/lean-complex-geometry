module

public import ComplexGeometry.Surface.Adjunction.Branch.BranchAdjunction
import ComplexGeometry.Manifold.Product.ProductDifferential
import ComplexGeometry.Manifold.Germ.AnalyticChart
public import ComplexGeometry.Curve.Chart.CurveParameter
import ComplexGeometry.Divisor.NormalBundle.NormalChart
import ComplexGeometry.LineBundle.Section.Differential.Normal

/-!
# The adjunction multiplier in a product equation along one branch
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [IsManifold 𝓘(ℂ,E) ∞ X] {i : B → X}

namespace LineCocycle

variable {ι : Type*} {L : LineCocycle E X ι} (s : L.sections)
  (e : Basis (Fin 2) ℂ E) (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)
  (hinj : ∀ b, Injective (modelDifferential ℂ E i b)) (hz : ∀ b, s.val (i b) = 0)

variable [FiniteDimensional ℂ E] {b : B} {f g u : X → ℂ}
  (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f (i b))
  (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g (i b))
  (hu : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ u (i b))
  (he : f * g =ᶠ[𝓝 (i b)] L.coeff s.val (L.indexAt (i b)) * u)
  (hf' : f ∘ i =ᶠ[𝓝 b] curveParameter b)
  (hg' : g ∘ i =ᶠ[𝓝 b] fun _ ↦ 0)

include hf hg hu he hf' hg' in
theorem branchAdjunction_equation (v : E) :
    let A := (canonicalLine ℂ B).homLine (((canonicalLine E X).tensor L).pullback hi)
    curveParameter b * (fun y ↦ chartDifferential E ℂ g (i b) (i y) v) =ᶠ[𝓝 b]
      A.coeff (branchAdjunction s e hi hinj hz).val (A.indexAt b) *
        (fun y ↦ u (i y) * planeArea e (chartDifferential ℂ E i b y 1) v) := by
  let j := L.indexAt (i b)
  have hr := L.mem_sections_iff_at_index.mp s.property (i b)
  have ht := (hi b).continuousAt
  filter_upwards [NormalProjection.eventually_chart (L := L.pullback hi) hi b,
    ht.eventually (eventually_contMDiffAt_scalar hf),ht.eventually (eventually_contMDiffAt_scalar hg),
    ht.eventually (eventually_contMDiffAt_scalar hr),ht.eventually (eventually_contMDiffAt_scalar hu),
    ht.eventually he.eventually_nhds,hf',hg'] with y hy hf₁ hg₁ hr₁ hu₁ he₁ hf₂ hg₂
  have h := modelDifferential_of_eq_products hf₁ hg₁ hr₁ hu₁ he₁ hg₂
    (coeff_zero_along s hz j y) ((preferredToChart hy.2.1).symm v)
  have hm : i y ∈ L.domain j := hy.2.2
  change f (i y) = curveParameter b y at hf₂
  rw [hf₂,sectionDifferential_change s (hz y) hm] at h
  dsimp only [Pi.mul_apply]
  rw [chartDifferential_scalar hy.2.1,mul_left_comm _ (u (i y))]
  exact h.trans (congrArg (u (i y) * ·)
    (branchMultiplier_coeff s e hi hinj hz hy.1 hy.2.1 v).symm)

end LineCocycle

end ComplexGeometry
