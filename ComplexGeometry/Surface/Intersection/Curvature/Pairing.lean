module

import ComplexGeometry.LineBundle.Curvature.TensorProduct
import ComplexGeometry.LineBundle.Euler.EulerOperations
public import ComplexGeometry.LineBundle.Curvature.Closedness
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.Surface.Period.Pointwise.Representatives
import ComplexGeometry.LineBundle.Euler.TensorAdditivity
import ComplexGeometry.Surface.Intersection.Curvature.UnitLocus
import ComplexGeometry.Surface.Period.Pointwise.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Representatives for the surface intersection form
-/

@[expose] public noncomputable section

open TopologicalSpace ComplexGeometry Complex Filter Function Set TauCeti ContinuousAlternatingMap
open scoped Topology ContDiff Manifold TauCeti.ComplexManifold
open ComplexGeometry.SurfaceAnalysis.Pointwise ComplexGeometry.SurfaceAnalysis.Potentials
namespace ComplexGeometry.SurfaceAnalysis.Curvature
set_option maxHeartbeats 970000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "R" => 𝓘(ℝ,E)
local notation "C" => 𝓘(ℂ,E)
local notation "D" => 𝓘(ℝ,ℂ)
local notation "J" => 𝓘(ℂ)

variable {x : M}

open Module AlgebraicTopology ComplexGeometry.Singular
variable [T2Space M] [CompactSpace M] [ConnectedSpace M] (h : finrank ℂ E = 2)

def forms : Representatives (E:=E) (M:=M) (surfaceIntersectionForm M h) where
  holds c F := ∃ (ι : Type) (L : LineCocycle E M ι) (a : Weight L),
      L.eulerClass = c ∧ a.form = F
  add := by
    rintro x y u v ⟨ι,L,a,rfl,rfl⟩ ⟨κ,K,b,rfl,rfl⟩
    exact ⟨_,L.tensor K,a.tensor b,L.eulerClass_tensor K,a.form_tensor b⟩
  mult := by
    rintro x u ⟨ι,L,a,rfl,rfl⟩ k
    exact ⟨_,L.power k,a.power k,L.eulerClass_power k,a.form_power k⟩
  closed := by
    rintro x u ⟨ι,L,a,rfl,rfl⟩
    exact a.closed
  cover := by
    rintro x y u v ⟨ι,L,a,rfl,rfl⟩ ⟨κ,K,b,rfl,rfl⟩ hz
    obtain ⟨U,V,s,t,hU,hV,hc,hs,ht⟩ := covered_of_orthogonal h L K hz
    exact ⟨U,V,hU,hV,hc,primitive_of_unit a hU hs,primitive_of_unit b hV ht⟩

theorem forms_orthogonal {ι κ : Type} {L : LineCocycle E M ι} {K : LineCocycle E M κ}
    (a : Weight L) (b : Weight K) (hz : L.intersectionNumber h K = 0) :
    integrated M h a.form b.form = 0 := by
  obtain ⟨U,V,s,t,hU,hV,hc,hs,ht⟩ := covered_of_orthogonal h L K hz
  exact integrated_orthogonal h a.closed b.closed hU hV hc
    (primitive_of_unit a hU hs) (primitive_of_unit b hV ht)

end ComplexGeometry.SurfaceAnalysis.Curvature
