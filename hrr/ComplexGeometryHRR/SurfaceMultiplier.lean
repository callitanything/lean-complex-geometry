module

public import ComplexGeometryHRR.ChartSourceValue
public import ComplexGeometry.Analysis.Dolbeault.RealAtlas
public import AtiyahSinger.Topology.LocalHomologyChart
public import ComplexGeometry.Topology.Orientation.Product.PlaneOrientation
public import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars

@[expose] public section

/-! In a fixed complex two-plane compare the positive Euclidean cycle
with the generator used by surface intersections. -/

noncomputable section
open CategoryTheory AtiyahSinger TauCeti ComplexGeometry.Singular
open ComplexGeometry.DolbeaultRealAtlas
namespace IndexInterop

local notation "W" => RealModel 2
local notation "V" => ℂ × ℂ

def modelPair : (Fin 2 → ℂ) ≃L[ℂ] V :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])

def planeReal : W ≃L[ℝ] V :=
  (toComplex 2).trans (modelPair.restrictScalars' ℝ)

def planeCenter (a : W) : C(W,V) :=
  ⟨fun u ↦ planeReal (u - a), planeReal.continuous.comp (continuous_id.sub continuous_const)⟩

theorem planeCenter_punctured (a : W) :
    Set.MapsTo (planeCenter a) ({a}ᶜ : Set W) ({0}ᶜ : Set V) :=
  fun _ hu h ↦ hu (sub_eq_zero.mp (planeReal.map_eq_zero_iff.mp h))

def planeIndexOrigin : relativeSingularHomology ℤ ({0}ᶜ : Set V) 4 :=
  relativeSingularHomologyMap ℤ (⟨planeReal,planeReal.continuous⟩ : C(W,V))
    (A := {v | v ≠ 0}) (B := ({0}ᶜ : Set V))
    (fun _ h h0 ↦ h (planeReal.map_eq_zero_iff.mp h0)) 4
    (realOrientationCycle (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation)

theorem recenter_euclidean (a : W) :
    relativeSingularHomologyMap ℤ (planeCenter a) (planeCenter_punctured a) 4
      (euclideanLocalOrientationCycle 4 a) = planeIndexOrigin := by
  let f : C(W,W) := ⟨fun u ↦ a + u, continuous_const.add continuous_id⟩
  have hf : Set.MapsTo f {v | v ≠ 0} ({a}ᶜ : Set W) :=
    fun _ h h0 ↦ h (add_left_cancel (h0.trans (add_zero a).symm))
  let g : C(W,V) := ⟨planeReal,planeReal.continuous⟩
  have hg : Set.MapsTo g {v | v ≠ 0} ({0}ᶜ : Set V) :=
    fun _ h h0 ↦ h (planeReal.map_eq_zero_iff.mp h0)
  have he (u : W) : planeCenter a (f u) = g u := by
    change planeReal (a + u - a) = planeReal u
    rw [add_sub_cancel_left]
  exact relative_comp_value f (planeCenter a) g hf (planeCenter_punctured a) hg he 4 _

abbrev planeCoreOrigin :=
  holomorphicPlaneOrientation.localOrientation (n := 3) real_dimension_plane

def surfaceMultiplier : ℤ :=
  (planeCoreOrigin.property.linearEquiv (localIso real_dimension_plane (0 : V))).symm
    ((relativeHomologyIso ℤ ({0}ᶜ : Set V) 4).hom planeIndexOrigin)

theorem surfaceMultiplier_eq :
    (relativeHomologyIso ℤ ({0}ᶜ : Set V) 4).hom planeIndexOrigin =
      surfaceMultiplier • planeCoreOrigin.val := by
  rw [← planeCoreOrigin.property.linearEquiv_apply (localIso real_dimension_plane (0 : V))]
  exact ((planeCoreOrigin.property.linearEquiv
    (localIso real_dimension_plane (0 : V))).apply_symm_apply _).symm

end IndexInterop
