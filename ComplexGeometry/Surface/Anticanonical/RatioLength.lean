module

import ComplexGeometry.Surface.Anticanonical.LengthBound
import ComplexGeometry.LineBundle.Stalk.RatioIdeal
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
import ComplexGeometry.Surface.Intersection.Local.IntersectionStalk

/-!
# Local algebras on a chart of the pencil
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module holomorphicGerms

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
variable {a : M} {u : (H.power 2).sections}

theorem finrank_ratio_pair_le_two (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (ha : a ∈ commonZeros s t) (hn : ∀ c : ℂ, t ≠ c • s) (hv : u.val a ≠ 0)
    (c b : ℂ) {x : M} (hx : s.val x ≠ 0)
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ t.val y / s.val y - c) x)
    (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ u.val y / s.val y ^ 2 - b) x) :
    FiniteDimensional ℂ (↥(holomorphicGerms E x) ⧸ Ideal.span {ofFun hf,ofFun hg}) ∧
      finrank ℂ (↥(holomorphicGerms E x) ⧸ Ideal.span {ofFun hf,ofFun hg}) ≤ 2 := by
  have hs : (H.powSection s 2).val x ≠ 0 := pow_ne_zero 2 hx
  have he : intersectionIdeal (t - c • s) (u - b • H.powSection s 2) x =
      Ideal.span {ofFun hf,ofFun hg} := by
    rw [intersectionIdeal,Ideal.span_insert,span_sectionGerm_sub_smul t hx,
      span_sectionGerm_sub_smul u hs,Ideal.span_insert (ofFun hf)]
    rfl
  rw [← he]
  exact localIntersection_with_square_le_two hu hp ha hn hv c b x

end ComplexGeometry.LineCocycle
