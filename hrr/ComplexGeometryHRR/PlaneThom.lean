module

public import ComplexGeometryHRR.PlaneSign
public import ComplexGeometryHRR.LineModel
public import ComplexGeometryHRR.RelativeClass
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
public import AtiyahSinger.Topology.ComplexLineChern
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

noncomputable section
open Bundle Module CategoryTheory TauCeti
namespace IndexInterop

theorem down_orientation :
    TopPair.singularCohomologyMap downPlane.complZeroPairIso.hom 2
        (planeOrientation.localCohomologyClass Complex.finrank_real_complex) =
      liftedOrientation.localCohomologyClass dim_lift := by
  have h := Orientation.singularCohomologyMap_localCohomologyClass downPlane
    liftedOrientation dim_lift Complex.finrank_real_complex
  have he : liftedOrientation.map _ downPlane.toLinearEquiv = planeOrientation := by
    rw [liftedOrientation, ← Orientation.map_trans]
    simp
  rw [he] at h
  exact h

variable {X : Type} [TopologicalSpace X] (E : X → Type)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]

local instance : VectorBundle ℝ ℂ E := VectorBundle.restrictScalars ℝ ℂ ℂ E

def underlyingPlane : VectorBundleOrientation ℂ E (Fin 2) :=
  VectorBundleOrientation.reindex (finCongr (by rw [finrank_self, mul_one]))
    (VectorBundleOrientation.complex ℂ E)

def planeThom : (thomPair ℂ E).singularCohomology (AtiyahSinger.singularCoefficient ℤ) ℤ
    (AtiyahSinger.singularCoefficient ℤ) 2 :=
  (underlyingPlane E).thomClass Complex.finrank_real_complex

def lineFrame (x : X) : E x ≃L[ℂ] ℂ :=
  (trivializationAt ℂ E x).continuousLinearEquivAt ℂ x
    (FiberBundle.mem_baseSet_trivializationAt' (F := ℂ) (E := E) x)

def realFrame (x : X) : E x ≃L[ℝ] ℂ :=
  (trivializationAt ℂ E x).continuousLinearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt' (F := ℂ) (E := E) x)

theorem realFrame_eq (x : X) (w : E x) : realFrame E x w = lineFrame E x w := rfl

theorem realFrame_inv (x : X) (z : ℂ) : (realFrame E x).symm z = (lineFrame E x).symm z := by
  apply (realFrame E x).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, realFrame_eq, ContinuousLinearEquiv.apply_symm_apply]

theorem plane_thom_fiber (x : X) :
    TopPair.singularCohomologyMap (fiberThomPairMap ℂ E x) 2 (planeThom E) =
      TopPair.singularCohomologyMap (realFrame E x).complZeroPairIso.hom 2
        (planeOrientation.localCohomologyClass Complex.finrank_real_complex) := by
  let c := trivializationAt ℂ E x
  have hx : x ∈ c.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have he := (underlyingPlane E).singularCohomologyMap_fiberThomPairMap_thomClass
    Complex.finrank_real_complex c hx
  have ht : c.mapOrientation _ hx (underlyingPlane E x) = planeOrientation :=
    VectorBundleOrientation.mapOrientation_reindex_complex ℂ E _ c hx
  rw [ht] at he
  exact he

end IndexInterop
end
