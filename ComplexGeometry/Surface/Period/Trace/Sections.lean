module

import ComplexGeometry.Surface.Period.Trace.Commutator
public import TauCeti.Algebra.Module.LinearMap.Index
public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.Trivial
public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.Section
public import ComplexGeometry.Surface.Period.Trace.Product

/-!
# Writing the trace operator on a trivial line bundle
-/

@[expose] public noncomputable section

open Complex Module Filter Function Set TopologicalSpace TauCeti
open ComplexGeometry.SurfaceAnalysis.Pointwise ComplexGeometry
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison

open scoped ContDiff Manifold TauCeti.ComplexManifold Topology

namespace ComplexGeometry.SurfaceAnalysis.Potentials

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "J" => 𝓘(ℝ,E)

set_option maxHeartbeats 710000
set_option backward.isDefEq.respectTransparency false

variable {U : M → Opens M} {z w : A (holomorphicAdditiveSheaf E M) U 1}
local notation "C" => 𝓘(ℝ,ℂ)
variable [T2Space M]

variable [CompactSpace M] {ι : Type} [Fintype ι] (e : ι → M → E)

local notation "Smooth" => C^∞⟮J, M; ℝ⟯
variable (v : ι → FieldSection E M)

variable {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [TopologicalSpace Y] [ChartedSpace V Y]
  [IsManifold 𝓘(ℝ,V) ∞ Y] [T2Space Y]
local notation "J'" => 𝓘(ℝ,V)
local notation "Fy" => C^∞⟮J', Y; ℝ⟯
local notation "Sec" => Cₛ^∞⟮J'; ℝ, Bundle.Trivial Y ℝ⟯

variable (φ : Diffeomorph 𝓘(ℝ,V) 𝓘(ℝ,E) Y M ∞)

def pushF (g : Fy) : Smooth :=
  ⟨(⇑g) ∘ φ.symm, g.contMDiff.comp φ.symm.contMDiff⟩

def pullSec : Smooth ≃ₗ[ℝ] Sec where
  toFun f := ⟨fun y ↦ f (φ y), Bundle.Trivial.contMDiff_mk_iff.mpr
    ⟨contMDiff_id,f.contMDiff.comp φ.contMDiff⟩⟩
  invFun s := ⟨fun x ↦ s (φ.symm x),
    (Bundle.Trivial.contMDiff_mk_iff.mp s.contMDiff).2.comp φ.symm.contMDiff⟩
  left_inv f := by ext x; change f (φ (φ.symm x)) = _; rw [φ.apply_symm_apply]
  right_inv f := by ext x; change (f (φ.symm (φ x)) : ℝ) = _; rw [φ.symm_apply_apply]
  map_add' f g := by ext x; rfl
  map_smul' a f := by ext x; rfl

def scalarSection : Sec →ₗ[ℝ] Sec :=
  ((pullSec φ).arrowCongr (pullSec φ)) (scalarOp v)

omit [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ, V) ∞ Y] [T2Space Y] [T2Space M] [CompactSpace M] in
theorem scalarSection_apply (s : Sec) (y : Y) :
    scalarSection v φ s y = scalarOp v ((pullSec φ).symm s) (φ y) := rfl

omit [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ, V) ∞ Y] [T2Space Y] [T2Space M] [CompactSpace M] in
theorem scalarSection_index : (scalarSection v φ).index = (scalarOp v).index := by
  unfold scalarSection
  rw [LinearMap.index_arrowCongr]

omit [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ, V) ∞ Y] [T2Space Y] [T2Space M] [CompactSpace M] in
theorem section_comm (f g : Fy) (s : Sec) (y : Y) :
    smulCommutator ℝ g (smulCommutator ℝ f (scalarSection v φ)) s y =
      -2 * gradPair (values v) (φ y)
        (mvfderiv J (pushF φ f) (φ y)) (mvfderiv J (pushF φ g) (φ y)) * (s y : ℝ) := by
  have hc := scalar_double_comm v (pushF φ f) (pushF φ g) ((pullSec φ).symm s) (φ y)
  simp only [smulCommutator_apply_apply] at hc ⊢
  have he (w : Fy) : pushF φ w (φ y) = w y := by
    change w (φ.symm (φ y)) = _
    rw [φ.symm_apply_apply]
  have hs : (pullSec φ).symm s (φ y) = s y := by
    change (s (φ.symm (φ y)) : ℝ) = _
    rw [φ.symm_apply_apply]
  have eq : (scalarOp v ((pushF φ f) * ((pushF φ g) * (pullSec φ).symm s)) (φ y) -
      pushF φ f (φ y) * scalarOp v ((pushF φ g) * (pullSec φ).symm s) (φ y)) -
      pushF φ g (φ y) * (scalarOp v ((pushF φ f) * (pullSec φ).symm s) (φ y) -
      pushF φ f (φ y) * scalarOp v ((pullSec φ).symm s) (φ y)) = _ := hc
  rw [he,he,hs] at eq
  have hs' (a : Fy) (b : Sec) : (pullSec φ).symm (a • b) = pushF φ a * (pullSec φ).symm b := by
    ext x
    change ((a • b) (φ.symm x) : ℝ) = _
    rw [ContMDiffSection.smul_apply]
    rfl
  have subval (a b : Sec) : ((a - b) y : ℝ) = a y - b y := rfl
  simp only [subval,ContMDiffSection.smul_apply,scalarSection_apply,hs']
  exact eq

end ComplexGeometry.SurfaceAnalysis.Potentials
