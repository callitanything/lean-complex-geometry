module

public import ComplexGeometry.Sheaf.Function.HolomorphicPrimitive
public import ComplexGeometry.Manifold.OneForm.Integral.SmoothPeriodCorrection
public import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

/-!
# A smooth splitting of a holomorphic Čech cocycle
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace Filter Function Set
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology ContDiff Manifold
open ComplexGeometry

namespace ComplexGeometry.SurfaceAnalysis
namespace Potentials

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {ι : Type} {U : ι → Opens M}

set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
variable (z : A (holomorphicAdditiveSheaf E M) U 1)

def value (i j : ι) (x : M) : ℂ := by
  classical
  let f : HolomorphicFunction E (U i ⊓ U j : Opens M) :=
    edge (holomorphicAdditiveSheaf E M).obj U z i j inf_le_left inf_le_right
  exact if h : x ∈ (U i ⊓ U j : Opens M) then f ⟨x,h⟩ else 0

theorem value_eq {W : Opens M} (i j : ι) (hi : W ≤ U i) (hj : W ≤ U j) (x : W) :
    value z i j x =
      (show HolomorphicFunction E W from
        edge (holomorphicAdditiveSheaf E M).obj U z i j hi hj) x := by
  classical
  dsimp only [value]
  rw [dite_eq_left (show x.val ∈ (U i ⊓ U j : Opens M) from ⟨hi x.property,hj x.property⟩)]
  rfl

theorem holomorphic_value {i j : ι} {x : M} (hi : x ∈ U i) (hj : x ∈ U j) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (value z i j) x := by
  let W : Opens M := U i ⊓ U j
  let f : HolomorphicFunction E W :=
    edge (holomorphicAdditiveSheaf E M).obj U z i j inf_le_left inf_le_right
  have eq : (fun y : W ↦ value z i j y.val) = f.val := by
    funext y
    exact value_eq z i j inf_le_left inf_le_right y
  have hc : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y : W ↦ value z i j y.val) := eq.symm ▸ f.contMDiff
  exact (contMDiffAt_subtype_iff (f := value z i j) (x := (⟨x,hi,hj⟩ : W))).mp (hc _)

theorem split_edge {Y : TopCat.{0}} (P : Y.Presheaf AddCommGrpCat.{0}) {U : ι → Opens Y}
    (c : C P U 1) (hc : coboundary P U 1 c = 0) (i j k : ι)
    {W : Opens Y} (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k) :
    edge P U c i j hi hj + edge P U c j k hj hk = edge P U c i k hi hk := by
  have t := (cocycle_edges P U c hc i j k hi hj hk).2.2
  rw [(cocycle_edges P U c hc i k k hi hk hk).2.1, ← sub_eq_add_neg] at t
  exact sub_eq_zero.mp t

theorem add_value (hz : d (holomorphicAdditiveSheaf E M) U 1 z = 0)
    {i j k : ι} {x : M} (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    value z i j x + value z j k x = value z i k x := by
  let W : Opens M := U i ⊓ U j ⊓ U k
  let a : W := ⟨x,⟨hi,hj⟩,hk⟩
  have h₁ : W ≤ U i := (inf_le_left.trans inf_le_left)
  have h₂ : W ≤ U j := (inf_le_left.trans inf_le_right)
  have h₃ : W ≤ U k := inf_le_right
  let P := (holomorphicAdditiveSheaf E M).obj
  have he := split_edge P z hz i j k h₁ h₂ h₃
  let ev : S P W →+ ℂ := {
    toFun := fun t ↦ (show HolomorphicFunction E W from t) a
    map_zero' := rfl
    map_add' := by intros; rfl
  }
  exact (congrArg₂ (· + ·) (value_eq z i j h₁ h₂ a) (value_eq z j k h₂ h₃ a)).trans
    (((ev.map_add _ _).symm.trans (congrArg ev he)).trans (value_eq z i k h₁ h₃ a).symm)

end Potentials
end ComplexGeometry.SurfaceAnalysis
