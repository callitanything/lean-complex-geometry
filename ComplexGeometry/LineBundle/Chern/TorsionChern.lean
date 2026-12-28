module

public import ComplexGeometry.LineBundle.Chern.RationalChern
public import ComplexGeometry.LineBundle.Picard.Chern

/-!
# Vanishing of rational Chern classes for torsion lines
-/

public section

open ANNS.AlgebraicTopology

namespace ComplexGeometry.LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [ParacompactSpace M]
  {L : LineCocycle E M ι}

theorem rationalFirstChern_eq_zero_of_torsion
    (h : L.firstChern ∈ Submodule.torsion ℤ (SingularCohomology M ℤ 2)) :
    L.rationalFirstChern = 0 := by
  obtain ⟨n,hn⟩ := h
  change (n : ℤ) • L.firstChern = 0 at hn
  have he := congrArg (evalSingular M ℤ 2) hn
  rw [map_smul,map_zero] at he
  apply (rationalize_eq_zero_iff L.firstChern).mpr
  ext z
  have hz := DFunLike.congr_fun he z
  rw [LinearMap.smul_apply,zsmul_eq_mul,LinearMap.zero_apply] at hz
  exact (mul_eq_zero.mp hz).resolve_left (nonZeroDivisors.ne_zero n.property)

theorem IsTorsion.rationalFirstChern_eq_zero (h : L.IsTorsion) :
    L.rationalFirstChern = 0 :=
  rationalFirstChern_eq_zero_of_torsion h.firstChern_mem_torsion

theorem IsTorsion.admitsFlatPresentation (h : L.IsTorsion) : L.AdmitsFlatPresentation :=
  L.rationalFirstChern_eq_zero_iff.mp h.rationalFirstChern_eq_zero

end ComplexGeometry.LineCocycle
