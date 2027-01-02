module

public import ComplexGeometry.Sheaf.Comparison.Real.ImaginaryPrimitive
public import ComplexGeometry.Sheaf.Constant.Holomorphic.Basic
import ComplexGeometry.AnalyticSet.Extremum.HolomorphicMinimum

/-!
# Real holomorphic cochains as locally constant cochains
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {U : X → Opens X}

theorem isLocallyConstant_of_zero_imaginary {W : Opens X} {f : HolomorphicFunction E W}
    (h : ∀ x, (f x).im = 0) : IsLocallyConstant f.val := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  apply constantAtImaginaryMin_of_contMDiff (E := E) (M := W) f.contMDiff x
  filter_upwards [] with y
  change (f x).im ≤ (f y).im
  rw [h,h]

set_option backward.isDefEq.respectTransparency false in
theorem exists_real_cochain_of_im_eq_zero
    (z : A (holomorphicAdditiveSheaf E X) U 1)
    (hz : ∀ (W : Opens X) (i j : X) (hi : W ≤ U i) (hj : W ≤ U j) (v : W),
      (holomorphicEdge z i j hi hj v).im = 0) :
    ∃ v : A (GX (TopCat.of X) ℝ) U 1,
      cm U (constantToHolomorphic E X Complex.ofRealHom.toAddMonoidHom) 1 v = z := by
  let f (t : Fin 2 → X) : HolomorphicFunction E (meet (X := TopCat.of X) U t) := z t
  have he (t : Fin 2 → X) (x : meet (X := TopCat.of X) U t) : (f t x).im = 0 := by
    obtain ⟨i,j,rfl⟩ : ∃ i j, t = ![i,j] :=
      ⟨t 0,t 1, by funext k; fin_cases k <;> rfl⟩
    exact hz (meet (X := TopCat.of X) U ![i,j]) i j (fun _ h ↦ h 0) (fun _ h ↦ h 1) x
  let v : A (GX (TopCat.of X) ℝ) U 1 :=
    fun t ↦ ⟨_,(isLocallyConstant_of_zero_imaginary (he t)).comp Complex.re⟩
  refine ⟨v,?_⟩
  funext t
  change (_ : HolomorphicFunction E (meet (X := TopCat.of X) U t)) = _
  ext x
  change ((f t x).re : ℂ) = f t x
  exact Complex.ext rfl (he t x).symm

omit [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem injective_real_holomorphic_cochain (U : X → Opens X) (q : ℕ) :
    Injective (cm U (constantToHolomorphic E X Complex.ofRealHom.toAddMonoidHom) q) := by
  intro a b h
  funext t
  apply Subtype.ext
  funext x
  exact Complex.ofReal_injective (congrArg
    (fun f : HolomorphicFunction E (meet (X := TopCat.of X) U t) ↦ f x) (congrFun h t))

end ComplexGeometry
