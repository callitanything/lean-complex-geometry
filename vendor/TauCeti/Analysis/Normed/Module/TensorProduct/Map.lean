/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Module/TensorProduct/Map.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Normed.Module.TensorProduct.InjectiveSeminorm
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Functoriality of the projective and injective tensor products

Bounded operators `f : E →L[𝕜] E'` and `g : F →L[𝕜] F'` induce the operator
`x ⊗ₜ y ↦ f x ⊗ₜ g y` on algebraic tensor products. This file shows that it is bounded, with norm
at most `‖f‖ * ‖g‖`, for both the projective and the injective seminorm. Together with the values
on pure tensors over `ℝ` and `ℂ`, this says that both are uniform cross norms. The induced
operators `ProjectiveTensor.mapL f g` and `InjectiveTensor.mapL f g` respect identities and
composition, and the contraction from the projective to the injective tensor product is natural
with respect to them. Composing the operator that the universal property
`ProjectiveTensor.liftIsometry` attaches to a bilinear map with `ProjectiveTensor.mapL f g`
precomposes that bilinear map with `f` and `g`.

On the dual of `E'`, the operator induced by `map f g u` is
`g ∘L contractStrongDual u ∘L f*`, where `f*` is the adjoint `ContinuousLinearMap.precomp 𝕜 f`
(`TensorProduct.contractStrongDual_map`); with `‖f*‖ ≤ ‖f‖` this gives the injective bound.

## Main definitions

* `TauCeti.ProjectiveTensor.mapL` and `TauCeti.InjectiveTensor.mapL`: the operators induced by a
  pair of bounded operators, with `ProjectiveTensor.mapL` bundled bilinearly as
  `TauCeti.ProjectiveTensor.mapLBilinear`.

## Main results

* `TensorProduct.projectiveSeminorm_map_le` and `TensorProduct.injectiveSeminorm_map_le`: the
  seminorm of `map f g u` is at most `‖f‖ * ‖g‖` times the seminorm of `u`.
* `TauCeti.ProjectiveTensor.norm_mapL_le` and `TauCeti.InjectiveTensor.norm_mapL_le`:
  `‖mapL f g‖ ≤ ‖f‖ * ‖g‖`.
* `TauCeti.ProjectiveTensor.mapL_comp` and `TauCeti.InjectiveTensor.mapL_comp`: functoriality.
* `TauCeti.ProjectiveTensor.toInjectiveTensor_comp_mapL`: naturality of the contraction from the
  projective to the injective tensor product.

## References

* R. A. Ryan, *Introduction to Tensor Products of Banach Spaces*, Springer, 2002, §§2.1, 3.1.

The construction of `ProjectiveTensor.mapL` follows Mathlib's `PiTensorProduct.mapL` for the
projective seminorm on finite-family tensor products.
-/

public section

open scoped TensorProduct

namespace TensorProduct

variable {𝕜 E E' F F' : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- The projective seminorm of `map f g u` is at most `‖f‖ * ‖g‖` times that of `u`. -/
theorem projectiveSeminorm_map_le (f : E →L[𝕜] E') (g : F →L[𝕜] F') (u : E ⊗[𝕜] F) :
    projectiveSeminorm 𝕜 E' F' (map f.toLinearMap g.toLinearMap u) ≤
      ‖f‖ * ‖g‖ * projectiveSeminorm 𝕜 E F u :=
  apply_le_mul_projectiveSeminorm (by positivity) (fun x y ↦
    calc projectiveSeminorm 𝕜 E' F' (map f.toLinearMap g.toLinearMap (x ⊗ₜ y))
        ≤ ‖f x‖ * ‖g y‖ := projectiveSeminorm_tmul_le (f x) (g y)
      _ ≤ (‖f‖ * ‖x‖) * (‖g‖ * ‖y‖) := by gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖f‖ * ‖g‖ * (‖x‖ * ‖y‖) := by ring) u

end TensorProduct

namespace TauCeti

variable {𝕜 E E' E'' F F' F'' G : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [SeminormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [SeminormedAddCommGroup F''] [NormedSpace 𝕜 F'']
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

namespace ProjectiveTensor

/-- The bounded operator `x ⊗ₜ y ↦ f x ⊗ₜ g y` between projective tensor products induced by
bounded operators `f` and `g`. -/
noncomputable def mapL (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    ProjectiveTensor 𝕜 E F →L[𝕜] ProjectiveTensor 𝕜 E' F' :=
  LinearMap.mkContinuous ((linearEquiv 𝕜 E' F').symm.toLinearMap ∘ₗ
      _root_.TensorProduct.map f.toLinearMap g.toLinearMap ∘ₗ (linearEquiv 𝕜 E F).toLinearMap)
    (‖f‖ * ‖g‖) fun u ↦ by
      simpa [norm_def] using TensorProduct.projectiveSeminorm_map_le f g u.toTensorProduct

/-- The induced operator acts on the underlying tensor by `TensorProduct.map`. -/
@[simp]
theorem mapL_apply (f : E →L[𝕜] E') (g : F →L[𝕜] F') (u : ProjectiveTensor 𝕜 E F) :
    mapL f g u = ⟨_root_.TensorProduct.map f.toLinearMap g.toLinearMap u.toTensorProduct⟩ := by
  simp [mapL]

/-- The induced operator sends `x ⊗ₜ y` to `f x ⊗ₜ g y`. -/
theorem mapL_tmul (f : E →L[𝕜] E') (g : F →L[𝕜] F') (x : E) (y : F) :
    mapL f g ⟨x ⊗ₜ y⟩ = ⟨f x ⊗ₜ g y⟩ := by
  simp

/-- The operator induced by `f` and `g` on projective tensor products has norm at most
`‖f‖ * ‖g‖`. -/
theorem norm_mapL_le (f : E →L[𝕜] E') (g : F →L[𝕜] F') : ‖mapL f g‖ ≤ ‖f‖ * ‖g‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

theorem mapL_add_left (f₁ f₂ : E →L[𝕜] E') (g : F →L[𝕜] F') :
    mapL (f₁ + f₂) g = mapL f₁ g + mapL f₂ g :=
  continuousLinearMap_ext fun _ _ ↦ by simp [TensorProduct.add_tmul]

theorem mapL_add_right (f : E →L[𝕜] E') (g₁ g₂ : F →L[𝕜] F') :
    mapL f (g₁ + g₂) = mapL f g₁ + mapL f g₂ :=
  continuousLinearMap_ext fun _ _ ↦ by simp [TensorProduct.tmul_add]

theorem mapL_smul_left (a : 𝕜) (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    mapL (a • f) g = a • mapL f g :=
  continuousLinearMap_ext fun _ _ ↦ by simp [← TensorProduct.smul_tmul']

theorem mapL_smul_right (a : 𝕜) (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    mapL f (a • g) = a • mapL f g :=
  continuousLinearMap_ext fun _ _ ↦ by simp [TensorProduct.tmul_smul]

variable (𝕜 E E' F F') in
/-- Bundled continuous bilinear operator sending `(f, g)` to `ProjectiveTensor.mapL f g`. -/
noncomputable def mapLBilinear :
    (E →L[𝕜] E') →L[𝕜] (F →L[𝕜] F') →L[𝕜] ProjectiveTensor 𝕜 E F →L[𝕜] ProjectiveTensor 𝕜 E' F' :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 mapL mapL_add_left mapL_smul_left mapL_add_right mapL_smul_right)
    1 fun f g ↦ by simpa using norm_mapL_le f g

@[simp] theorem mapLBilinear_apply (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    mapLBilinear 𝕜 E E' F F' f g = mapL f g := (rfl)

end ProjectiveTensor

namespace InjectiveTensor

end InjectiveTensor

end TauCeti
