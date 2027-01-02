module

import ComplexGeometry.Curve.Germ.CurveGermLength
public import ComplexGeometry.Curve.Germ.CurveOrder
public import ComplexGeometry.Manifold.Germ.HolomorphicGerms
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Order of an element of the local ring of a smooth curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

namespace holomorphicGerms

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  {b : B} {f : B → ℂ}

/-- Order in a smooth curve local ring, including the zero germ. -/
def curveOrder (u : holomorphicGerms ℂ b) : ℕ∞ := curveOrderAt (exists_rep u).choose b

@[simp] theorem curveOrder_ofFun (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f b) :
    curveOrder (ofFun hf) = curveOrderAt f b := by
  obtain ⟨h,he⟩ := (exists_rep (ofFun hf)).choose_spec
  exact curveOrderAt_congr ((ofFun_eq_iff h hf).mp he)

theorem curveOrder_eq_top (u : holomorphicGerms ℂ b) :
    curveOrder u = ⊤ ↔ u = 0 := by
  obtain ⟨f,hf,rfl⟩ := exists_rep u
  rw [curveOrder_ofFun,curveOrderAt_eq_top]
  exact (ofFun_eq_iff hf (contMDiffAt_const (c := (0 : ℂ)))).symm

variable [IsManifold 𝓘(ℂ) ∞ B]

theorem curveOrder_mul (u v : holomorphicGerms ℂ b) :
    curveOrder (u*v) = curveOrder u + curveOrder v := by
  obtain ⟨f,hf,rfl⟩ := exists_rep u
  obtain ⟨g,hg,rfl⟩ := exists_rep v
  change curveOrder (ofFun (hf.mul hg)) = _
  rw [curveOrder_ofFun,curveOrder_ofFun,curveOrder_ofFun]
  exact curveOrderAt_mul hf hg

theorem curve_mul_left_injective {u : holomorphicGerms ℂ b} (hu : u ≠ 0) :
    Injective (fun v ↦ u * v) := by
  intro v w he
  change u * v = u * w at he
  apply sub_eq_zero.mp
  have hz := (curveOrder_eq_top (u * (v - w))).mpr (by rw [mul_sub,he,sub_self])
  rw [curveOrder_mul,ENat.add_eq_top,curveOrder_eq_top,curveOrder_eq_top] at hz
  exact hz.resolve_left hu

theorem finiteDimensional_principal {u : holomorphicGerms ℂ b} (hu : u ≠ 0) :
    FiniteDimensional ℂ (↥(holomorphicGerms ℂ b) ⧸ Ideal.span {u}) := by
  obtain ⟨f,hf,rfl⟩ := exists_rep u
  exact finiteDimensional_quotient_ofFun hf
    (by rwa [← curveOrder_ofFun hf,Ne,curveOrder_eq_top])

theorem finrank_principal {u : holomorphicGerms ℂ b} (hu : u ≠ 0) :
    finrank ℂ (↥(holomorphicGerms ℂ b) ⧸ Ideal.span {u}) = (curveOrder u).toNat := by
  obtain ⟨f,hf,rfl⟩ := exists_rep u
  rw [curveOrder_ofFun]
  exact finrank_quotient_ofFun hf (by rwa [← curveOrder_ofFun hf,Ne,curveOrder_eq_top])

end holomorphicGerms

end ComplexGeometry
