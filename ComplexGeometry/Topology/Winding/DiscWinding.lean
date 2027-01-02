module

public import ComplexGeometry.Fibration.PuncturedDisc.PuncturedDiscLift
public import Mathlib.Topology.Covering.Quotient
public import ComplexGeometry.Analysis.HalfPlane.UpperDisc
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Winding number on the punctured unit disc

The lift of the positive loop travels once to the right in the
upper half-plane. This fixes the sign of the generator.
-/

@[expose] public noncomputable section

open Set Function

namespace ComplexGeometry.UpperDisc

@[instance_reducible] def shifts : MulAction (Multiplicative ℤ) upper where
  smul n z := ⟨z.val + (n.toAdd : ℂ), show 0 < (z.val + (n.toAdd : ℂ)).im by
    simpa using (show 0 < z.val.im from z.property)⟩
  one_smul z := Subtype.ext (show z.val + ((0 : ℤ) : ℂ) = z.val by simp)
  mul_smul m n z := Subtype.ext (show z.val + ((m.toAdd + n.toAdd : ℤ) : ℂ) =
    z.val + (n.toAdd : ℂ) + m.toAdd by push_cast; abel)

attribute [local instance] shifts

theorem quotient_shifts : IsQuotientCoveringMap proj (Multiplicative ℤ) := by
  apply (isQuotientCoveringMap_iff_isCoveringMap_and _ _).mpr
  refine ⟨covering,onto,⟨fun g ↦ ?_⟩,{left_cancel' := ?_, right_cancel' := ?_},?_⟩
  · exact (continuous_subtypeVal.add continuous_const).subtype_mk _
  · intro g x y h
    exact Subtype.ext (add_right_cancel (congrArg Subtype.val h :
      x.val + (g.toAdd : ℂ) = y.val + (g.toAdd : ℂ)))
  · intro g h x he
    have h' := add_left_cancel (congrArg Subtype.val he :
      x.val + (g.toAdd : ℂ) = x.val + (h.toAdd : ℂ))
    exact Multiplicative.toAdd.injective (by exact_mod_cast h')
  · intro x y
    rw [eq_comm,proj_eq_iff,MulAction.mem_orbit_iff]
    exact ⟨fun ⟨n,hn⟩ ↦ ⟨Multiplicative.ofAdd n,Subtype.ext hn.symm⟩,
      fun ⟨g,hg⟩ ↦ ⟨g.toAdd,congrArg Subtype.val hg.symm⟩⟩

def start : upper := ⟨Complex.I,show 0 < Complex.I.im by simp⟩

def turnLift : C(unitInterval,upper) :=
  ⟨fun t ↦ ⟨Complex.I + (t.val : ℂ),show 0 < (Complex.I + (t.val : ℂ)).im by simp⟩,
    (continuous_const.add (Complex.continuous_ofReal.comp continuous_subtypeVal)).subtype_mk _⟩

def turn : Path (proj start) (proj start) where
  toFun := proj ∘ turnLift
  continuous_toFun := covering.continuous.comp turnLift.continuous
  source' := congrArg proj (Subtype.ext (show Complex.I + ((0 : ℝ) : ℂ) = Complex.I by simp))
  target' := Subtype.ext (show q (Complex.I + ((1 : ℝ) : ℂ)) = q Complex.I by
    rw [Complex.ofReal_one,q_add_one])

def generator : FundamentalGroup disc (proj start) := .of (.mk turn)

def winding : FundamentalGroup disc (proj start) ≃* Multiplicative ℤ :=
  (quotient_shifts.fundamentalGroupEquiv ⟨start,rfl⟩).trans MulOpposite.opMulEquiv.symm

theorem winding_generator : winding generator = Multiplicative.ofAdd 1 := by
  apply quotient_shifts.isCancelSMul.right_cancel' _ _ start
  let e : proj ⁻¹' {proj start} := ⟨start,rfl⟩
  change (quotient_shifts.fundamentalGroupToMulOpposite e generator).unop • e.val = _
  rw [quotient_shifts.unop_fundamentalGroupToMulOpposite_smul]
  change (covering.monodromy (.mk turn) e).val = _
  rw [covering.monodromy_eq_apply_one (γ := turn) (e := e) (Γ := turnLift) rfl
    (Subtype.ext (show Complex.I + ((0 : ℝ) : ℂ) = Complex.I by simp))]
  exact Subtype.ext (show Complex.I + ((1 : ℝ) : ℂ) = Complex.I + ((1 : ℤ) : ℂ) by simp)

theorem exists_zpow_generator (a : FundamentalGroup disc (proj start)) :
    ∃ n : ℤ, a = generator ^ n := by
  refine ⟨(winding a).toAdd,winding.injective ?_⟩
  rw [map_zpow,winding_generator]
  apply Multiplicative.toAdd.injective
  change (winding a).toAdd = (winding a).toAdd • (1 : ℤ)
  simp

end ComplexGeometry.UpperDisc
