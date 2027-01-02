module

import ComplexGeometry.Sheaf.Comparison.Real.PeriodDifference
public import ComplexGeometry.Sheaf.Comparison.Real.ImaginaryPrimitive
import ComplexGeometry.Sheaf.Constant.Holomorphic.Basic

/-!
# A primitive of the oriented areas corrects the squared norms
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology Module
open ANNS.ChapterII

open scoped ComplexConjugate

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] {U : B → Opens B}

private theorem squareDifference_add (x y z : ℂ) (u v w : ℝ)
    (h : u + v - w = ((z - y) * conj (y - x)).im) :
    squareDifference y z - v - (squareDifference x z - w) + (squareDifference x y - u) = 0 := by
  have he := squareDifference_triple x y z
  apply Complex.ext
  · simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re,Complex.zero_re] at he ⊢
    linarith
  · simp only [Complex.add_im,Complex.sub_im,Complex.ofReal_im,squareDifference_im,Complex.zero_im]
    ring

omit [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B] in
/-- The order of the jumps uses the conjugate of the first edge. -/
theorem exists_corrected_square_cocycle
    (g : B → B → ℂ)
    (hg : ∀ i x, x ∈ U i → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (g i) x)
    (hl : ∀ (W : Opens B) (i j : B) (_ : W ≤ U i) (_ : W ≤ U j),
      IsLocallyConstant (fun v : W ↦ g j v - g i v))
    (c : B → B → B → ℝ)
    (hc : ∀ (W : Opens B) (i j : B) (_ : W ≤ U i) (_ : W ≤ U j),
      IsLocallyConstant (fun v : W ↦ c i j v))
    (ha : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
      c i j x + c j k x - c i k x =
        ((g k x - g j x) * conj (g j x - g i x)).im) :
    ∃ z : A (holomorphicAdditiveSheaf ℂ B) U 1, d (holomorphicAdditiveSheaf ℂ B) U 1 z = 0 ∧
      ∀ (W : Opens B) (i j : B) (hi : W ≤ U i) (hj : W ≤ U j) (v : W),
        (holomorphicEdge z i j hi hj v).im = ‖g j v‖ ^ 2 / 2 - ‖g i v‖ ^ 2 / 2 := by
  obtain ⟨y,_,hy⟩ := exists_squareDifference_cochain g hg hl
  let t : A (GX (TopCat.of B) ℝ) U 1 := fun e ↦
    ⟨fun v ↦ c (e 0) (e 1) v, hc _ _ _ (fun _ h ↦ h 0) (fun _ h ↦ h 1)⟩
  let F := holomorphicAdditiveSheaf ℂ B
  let z := y - cm U (constantToHolomorphic ℂ B Complex.ofRealHom.toAddMonoidHom) 1 t
  have he (W : Opens B) (i j : B) (hi : W ≤ U i) (hj : W ≤ U j) (v : W) :
      holomorphicEdge z i j hi hj v = squareDifference (g i v) (g j v) - c i j v := by
    change holomorphicEdge y i j hi hj v - (c i j v : ℂ) = _
    rw [hy]
  refine ⟨z,?_,fun W i j hi hj v ↦ ?_⟩
  · funext e
    obtain ⟨i,j,k,rfl⟩ : ∃ i j k, e = ![i,j,k] :=
      ⟨e 0,e 1,e 2,by funext l; fin_cases l <;> rfl⟩
    let W := meet (X := TopCat.of B) U ![i,j,k]
    have hi : W ≤ U i := fun _ h ↦ h 0
    have hj : W ≤ U j := fun _ h ↦ h 1
    have hk : W ≤ U k := fun _ h ↦ h 2
    change (_ : HolomorphicFunction ℂ W) = 0
    ext x
    have H := congrArg (fun q : F.obj.obj (op W) ↦ (show HolomorphicFunction ℂ W from q) x)
      (OrderedCech.delta_one _ U z i j k hi hj hk)
    change (show HolomorphicFunction ℂ W from d F U 1 z ![i,j,k]) x = _ at H
    rw [H]
    change holomorphicEdge z j k hj hk x - holomorphicEdge z i k hi hk x +
      holomorphicEdge z i j hi hj x = 0
    rw [he,he,he]
    exact squareDifference_add _ _ _ _ _ _ (ha i j k x (hi x.property)
      (hj x.property) (hk x.property))
  · rw [he,Complex.sub_im,Complex.ofReal_im,sub_zero,squareDifference_im]

end ComplexGeometry
