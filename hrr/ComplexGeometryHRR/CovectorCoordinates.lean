module

public import ComplexGeometryHRR.DisplayCovector
public import ComplexGeometryHRR.ExteriorColumns
public import ComplexGeometry.Analysis.Dolbeault.ExteriorComparison

@[expose] public section

noncomputable section
namespace IndexInterop

open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
open ANNS.ChapterIII.Bidegree.WithFrame.Connection
open ANNS.ChapterIII.Bidegree.FiberHodge ANNS.ChapterIII.OneOne
open ComplexGeometry ComplexGeometry.DolCoordinates ComplexGeometry.DolbeaultSymbol
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X]
  {n r : ℕ} {A : Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  (b : A.Pure n) (P : HolBundle.Presentation A V r)

local notation "W" => EuclideanSpace ℝ (Fin (n * 2))

open ANNS.ChapterIII.Wirtinger Complex
open scoped ComplexConjugate Matrix

theorem dual_of_derivative (B : Mat n) {f : H n → ℝ} {z : H n}
    (hd : DifferentiableAt ℝ f z) :
    dualSide .anti B f z = dualSide .anti B (fderiv ℝ f z) 0 := by
  have h : fderiv ℝ (ofReal ∘ f) z = fderiv ℝ (ofReal ∘ ⇑(fderiv ℝ f z)) 0 := by
    change fderiv ℝ (ofRealCLM ∘ f) z = fderiv ℝ (ofRealCLM ∘ ⇑(fderiv ℝ f z)) 0
    rw [fderiv_comp z ofRealCLM.differentiableAt hd, fderiv_comp 0
      ofRealCLM.differentiableAt (fderiv ℝ f z).differentiableAt,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
  funext i
  change conj (D (ofReal ∘ f) z (B *ᵥ ANNS.ChapterIII.OneOne.e i)) =
    conj (D (ofReal ∘ ⇑(fderiv ℝ f z)) 0 (B *ᵥ ANNS.ChapterIII.OneOne.e i))
  rw [D, D, h]

theorem dual_linear_apply (B : Mat n) (L : H n →L[ℝ] ℝ) (i : Fin n) :
    dualSide .anti B L 0 i = conj ((ofReal (L (B *ᵥ ANNS.ChapterIII.OneOne.e i)) -
      Complex.I * ofReal (L (Complex.I • (B *ᵥ ANNS.ChapterIII.OneOne.e i)))) / 2) := by
  change conj (D (ofRealCLM ∘ L) 0 (B *ᵥ ANNS.ChapterIII.OneOne.e i)) = _
  rw [D, fderiv_comp 0 ofRealCLM.differentiableAt L.differentiableAt,
    ofRealCLM.fderiv, ContinuousLinearMap.fderiv]
  rfl

def normalizedDual (B : Mat n) : (H n →L[ℝ] ℝ) →ₗ[ℝ] H n where
  toFun L := dualSide .anti B L 0
  map_add' L K := by
    funext i
    have h (v : H n) : (L + K) v = L v + K v := rfl
    simp only [Pi.add_apply, dual_linear_apply, h, ofReal_add, map_div₀, map_sub, map_add, map_mul]
    ring
  map_smul' c L := by
    funext i
    have h (v : H n) : (c • L) v = c * L v := rfl
    simp only [Pi.smul_apply, dual_linear_apply, h,
      ofReal_mul, map_div₀, map_sub, map_mul, conj_ofReal, RingHom.id_apply, Complex.real_smul]
    ring

def covectorCoordinates (x : X) (B : Mat n) :
    letI := DolbeaultRealAtlas.charted b
    (TangentSpace 𝓘(ℝ, W) x →L[ℝ] ℝ) →ₗ[ℝ] Euclidean n :=
  ((EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).symm.toLinearEquiv.restrictScalars ℝ).toLinearMap.comp
    ((normalizedDual B).comp (display_covector b P x))


end IndexInterop
