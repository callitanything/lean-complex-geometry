module

public import ComplexGeometry.Analysis.Dolbeault.FixedDisplay
public import Mathlib.Topology.VectorBundle.Basic
import ComplexGeometry.Analysis.Dolbeault.ChartSmooth
import ComplexGeometry.Analysis.Dolbeault.SmoothCoordinates
import ComplexGeometry.Manifold.Smooth.FiniteOperator

/-!
# A vector bundle core for finitely many form degrees
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Bundle ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe
open scoped ContDiff Manifold Classical

namespace ComplexGeometry.DolCoordinates

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  (b : A.Pure n) (P : HolBundle.Presentation A V r)
  {I : Type} [Fintype I] (p : ℕ) (q : I → ℕ)

abbrev ProductModel := ∀ i : I, Slot n r p (q i) → ℂ

/-- Change coordinates componentwise from the display at `j` to the display at `i`. -/
def productTransition (i j : X) (x : X) : ProductModel (n := n) (r := r) p q →L[ℂ] ProductModel (n := n) (r := r) p q :=
  ContinuousLinearMap.pi fun k ↦
    (transitionCLM (fixedDisplay b P i) (fixedDisplay b P j) p (q k) x).comp
      (ContinuousLinearMap.proj k)

omit [Fintype I] in
@[simp] theorem productTransition_apply (i j x : X) (w : ProductModel (n := n) (r := r) p q) (k : I) :
    productTransition b P p q i j x w k =
      transition (fixedDisplay b P i) (fixedDisplay b P j) x p (q k) (w k) := rfl

omit [Fintype I] in
theorem productTransition_self (i x : X) (hx : x ∈ (fixedDisplay b P i).base)
    (w : ProductModel (n := n) (r := r) p q) : productTransition b P p q i i x w = w := by
  funext k
  rw [productTransition_apply, transition_self (fixedDisplay b P i) x hx]
  rfl

omit [Fintype I] in
theorem productTransition_comp (i j k x : X) (hi : x ∈ (fixedDisplay b P i).base)
    (hj : x ∈ (fixedDisplay b P j).base) (hk : x ∈ (fixedDisplay b P k).base)
    (w : ProductModel (n := n) (r := r) p q) :
    productTransition b P p q i j x (productTransition b P p q j k x w) =
      productTransition b P p q i k x w := by
  funext t
  simp only [productTransition_apply]
  exact DFunLike.congr_fun (transition_comp (fixedDisplay b P i) (fixedDisplay b P j)
    (fixedDisplay b P k) x hi hj hk) (w t)

set_option backward.isDefEq.respectTransparency false in
/-- The componentwise family is real smooth on the intersection of the displays. -/
theorem productTransition_smooth (i j : X) :
    letI := DolbeaultRealAtlas.charted b
    ContMDiffOn 𝓘(ℝ,DolbeaultRealAtlas.RealModel n)
      𝓘(ℝ,ProductModel (n := n) (r := r) p q →L[ℂ] ProductModel (n := n) (r := r) p q) ∞
      (productTransition b P p q i j)
      (((fixedDisplay b P i).cut (fixedDisplay b P j).base).base : Set X) := by
  let := DolbeaultRealAtlas.charted b
  apply (ComplexGeometry.contMDiffOn_complexCLM_iff 𝓘(ℝ,DolbeaultRealAtlas.RealModel n)).mpr
  intro w
  apply contMDiffOn_pi_module_iff.mpr
  intro k
  apply (DolbeaultRealAtlas.contMDiffOn_iff_display b
    ((fixedDisplay b P i).cut (fixedDisplay b P j).base) _).mpr
  change ContDiffOn ℝ ∞ (fun z : H n ↦
      transition (fixedDisplay b P i) (fixedDisplay b P j)
        ((fixedDisplay b P i).e.symm z) p (q k) (w k))
    {z : H n | z ∈ (fixedDisplay b P i).e.target ∧
      (fixedDisplay b P i).e.symm z ∈ (fixedDisplay b P i).base ∧
      (fixedDisplay b P i).e.symm z ∈ (fixedDisplay b P j).base}
  exact transition_contDiffOn (fixedDisplay b P i) (fixedDisplay b P j) (w k)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  (e : F ≃L[ℂ] ProductModel (n := n) (r := r) p q)

/-- Coordinates change from the display at `i` to the display at `j`. -/
def modelTransition (i j : X) (x : X) : F →L[ℂ] F :=
  e.symm.toContinuousLinearMap.comp ((productTransition b P p q j i x).comp e.toContinuousLinearMap)

omit [Fintype I] in
theorem modelTransition_self (i x : X) (hx : x ∈ (fixedDisplay b P i).base) (v : F) :
    modelTransition b P p q e i i x v = v := by
  change e.symm (productTransition b P p q i i x (e v)) = v
  rw [productTransition_self b P p q i x hx]
  exact e.symm_apply_apply v

omit [Fintype I] in
theorem modelTransition_comp (i j k x : X) (hi : x ∈ (fixedDisplay b P i).base)
    (hj : x ∈ (fixedDisplay b P j).base) (hk : x ∈ (fixedDisplay b P k).base) (v : F) :
    modelTransition b P p q e j k x (modelTransition b P p q e i j x v) =
      modelTransition b P p q e i k x v := by
  change e.symm (productTransition b P p q k j x (e (e.symm
      (productTransition b P p q j i x (e v))))) =
    e.symm (productTransition b P p q k i x (e v))
  rw [e.apply_symm_apply, productTransition_comp b P p q k j i x hk hj hi]

theorem modelTransition_smooth (i j : X) :
    letI := DolbeaultRealAtlas.charted b
    ContMDiffOn 𝓘(ℝ,DolbeaultRealAtlas.RealModel n) 𝓘(ℝ,F →L[ℂ] F) ∞
      (modelTransition b P p q e i j)
      (((fixedDisplay b P i).cut (fixedDisplay b P j).base).base : Set X) := by
  let := DolbeaultRealAtlas.charted b
  have ht := productTransition_smooth b P p q j i
  have he := ComplexGeometry.ContMDiffOn.complexCLM_comp_fixed
    𝓘(ℝ,DolbeaultRealAtlas.RealModel n) ht e.toContinuousLinearMap e.symm.toContinuousLinearMap
  apply he.mono
  intro x hx
  exact ⟨hx.2,hx.1⟩

/-- The finite collection of bidegrees, glued by the recovered transitions. -/
def productCore : VectorBundleCore ℂ X F X where
  baseSet i := (fixedDisplay b P i).base
  isOpen_baseSet i := (fixedDisplay b P i).base.isOpen
  indexAt := id
  mem_baseSet_at := fixedDisplay_mem b P
  coordChange := modelTransition b P p q e
  coordChange_self := modelTransition_self b P p q e
  continuousOn_coordChange i j := by
    let := DolbeaultRealAtlas.charted b
    exact (modelTransition_smooth b P p q e i j).continuousOn
  coordChange_comp i j k x hx v :=
    modelTransition_comp b P p q e i j k x hx.1.1 hx.1.2 hx.2 v

/-- Every pair in the constructed trivialization atlas has real-smooth transition. -/
theorem productCore_atlas_smooth
    (t u : Trivialization F (π F (productCore b P p q e).Fiber))
    [MemTrivializationAtlas t] [MemTrivializationAtlas u] :
    letI := DolbeaultRealAtlas.charted b
    ContMDiffOn 𝓘(ℝ,DolbeaultRealAtlas.RealModel n) 𝓘(ℝ,F →L[ℂ] F) ∞
      (fun x ↦ (t.coordChangeL ℂ u x).toContinuousLinearMap) (t.baseSet ∩ u.baseSet) := by
  let := DolbeaultRealAtlas.charted b
  have ht : t ∈ FiberBundle.trivializationAtlas F (productCore b P p q e).Fiber := MemTrivializationAtlas.out
  have hu : u ∈ FiberBundle.trivializationAtlas F (productCore b P p q e).Fiber := MemTrivializationAtlas.out
  change t ∈ Set.range (productCore b P p q e).localTriv at ht
  change u ∈ Set.range (productCore b P p q e).localTriv at hu
  obtain ⟨i,rfl⟩ := ht
  obtain ⟨j,rfl⟩ := hu
  apply (modelTransition_smooth b P p q e i j).congr
  intro x hx
  ext v
  exact (productCore b P p q e).localTriv_coordChange_eq i j hx v

end ComplexGeometry.DolCoordinates
