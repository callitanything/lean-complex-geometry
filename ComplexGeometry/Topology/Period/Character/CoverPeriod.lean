module

public import ComplexGeometry.Topology.Homology.DegreeOne.Hurewicz
public import Mathlib.Topology.Homotopy.Lifting

/-!
# A homology character from an additive potential on a regular cover
-/

public section

open Function Set

namespace ComplexGeometry

open Singular

variable {R : Type*} [AddCommGroup R]

variable {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
  [MulAction G X] {p : X → Y}

/-- The period of a lifted loop is an endpoint difference. The formula
uses the actual monodromy, so it fixes the convention on signs. -/
theorem existsUnique_cover_period [PathConnectedSpace Y] (hp : IsQuotientCoveringMap p G)
    {u : X → R} (hu : ∀ g : G, ∃ r : R, ∀ x, u (g • x) = r + u x) :
    ∃! L : FirstHomology Y →+ R, ∀ (y : Y) (x : p ⁻¹' {y}) (a : FundamentalGroup Y y),
      L (hurewicz y a).toAdd = u (hp.isCoveringMap.monodromy a.asHom x).val - u x.val := by
  classical
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  obtain ⟨x₀, hx₀⟩ := hp.surjective y₀
  let e₀ : p ⁻¹' {y₀} := ⟨x₀, hx₀⟩
  have htrans (g : G) (x : X) : u (g • x) = (u (g • x₀) - u x₀) + u x := by
    obtain ⟨r, hr⟩ := hu g
    rw [hr x, hr x₀]
    abel
  let δ : Gᵐᵒᵖ →* Multiplicative R :=
    { toFun := fun g ↦ Multiplicative.ofAdd (u (g.unop • x₀) - u x₀)
      map_one' := by simp
      map_mul' := by
        intro g h
        change u ((h.unop * g.unop) • x₀) - u x₀ =
          (u (g.unop • x₀) - u x₀) + (u (h.unop • x₀) - u x₀)
        rw [mul_smul, htrans h.unop]
        abel }
  let φ : FundamentalGroup Y y₀ →* Multiplicative R :=
    δ.comp (hp.fundamentalGroupToMulOpposite e₀)
  let ψ : Multiplicative (FirstHomology Y) →* Multiplicative R :=
    (isAbelianization_hurewicz y₀).lift φ
  let L : FirstHomology Y →+ R := ψ.toAdditive
  have hL (a : FundamentalGroup Y y₀) : L (hurewicz y₀ a).toAdd =
      u (hp.isCoveringMap.monodromy a.asHom e₀).val - u x₀ := by
    have hh := (isAbelianization_hurewicz y₀).lift_apply_apply φ a
    change ψ (hurewicz y₀ a) = φ a at hh
    change (ψ (hurewicz y₀ a)).toAdd = _
    rw [hh]
    change u ((hp.fundamentalGroupToMulOpposite e₀ a).unop • x₀) - u x₀ = _
    rw [hp.unop_fundamentalGroupToMulOpposite_smul]
  have hperiod {y z : Y} (γ : Path.Homotopic.Quotient y z)
      (e e' : p ⁻¹' {y}) :
      u (hp.isCoveringMap.monodromy γ e).val - u e.val =
        u (hp.isCoveringMap.monodromy γ e').val - u e'.val := by
    have hsame : p e.val = p e'.val := e.property.trans e'.property.symm
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (hp.apply_eq_iff_mem_orbit.mp hsame)
    have hfib : hp.toPermFiber y g e' = e := by
      apply Subtype.ext
      simpa only [hp.toPermFiber_apply_apply_coe] using hg
    rw [← hfib, hp.monodromy_toPermFiber]
    change u (g • (hp.isCoveringMap.monodromy γ e').val) - u (g • e'.val) = _
    have h1 := htrans g (hp.isCoveringMap.monodromy γ e').val
    have h2 := htrans g e'.val
    rw [h1,h2]
    abel
  refine ⟨L, ?_, ?_⟩
  · intro y e a
    let γ : Path.Homotopic.Quotient y₀ y := .mk (PathConnectedSpace.joined y₀ y).somePath
    let e₁ := hp.isCoveringMap.monodromy γ e₀
    let b : FundamentalGroup Y y₀ := FundamentalGroup.fromPath (γ.trans (a.toPath.trans γ.symm))
    have hedge : Singular.pathEdge γ + Singular.pathEdge γ.symm = 0 := by
      have hh := Singular.pathEdge_trans γ γ.symm
      rw [Path.Homotopic.Quotient.trans_symm] at hh
      have hrefl : Singular.pathEdge (Path.Homotopic.Quotient.refl y₀) = 0 := by
        have h := hurewicz_edge y₀ (1 : FundamentalGroup Y y₀)
        change (firstHomologyEquivCycles Y (hurewicz y₀ 1).toAdd).val =
          Singular.pathEdge (Path.Homotopic.Quotient.refl y₀) at h
        simpa using h.symm
      rw [hrefl] at hh
      exact hh.symm
    have hhom : (hurewicz y₀ b).toAdd = (hurewicz y a).toAdd := by
      apply (firstHomologyEquivCycles Y).injective
      apply Subtype.ext
      rw [hurewicz_edge, hurewicz_edge]
      change Singular.pathEdge (γ.trans (a.toPath.trans γ.symm)) = Singular.pathEdge a.toPath
      rw [Singular.pathEdge_trans, Singular.pathEdge_trans]
      calc
        _ = Singular.pathEdge a.toPath + (Singular.pathEdge γ + Singular.pathEdge γ.symm) := by abel
        _ = _ := by rw [hedge, add_zero]
    have hmove : hp.isCoveringMap.monodromy b.asHom e₀ =
        hp.isCoveringMap.monodromy γ.symm (hp.isCoveringMap.monodromy a.asHom e₁) := by
      change hp.isCoveringMap.monodromy (γ.trans (a.toPath.trans γ.symm)) e₀ = _
      rw [IsCoveringMap.monodromy_trans_apply, IsCoveringMap.monodromy_trans_apply]
    have hback : hp.isCoveringMap.monodromy γ.symm e₁ = e₀ := by
      change hp.isCoveringMap.monodromy γ.symm (hp.isCoveringMap.monodromy γ e₀) = e₀
      rw [← IsCoveringMap.monodromy_trans_apply, Path.Homotopic.Quotient.trans_symm,
        IsCoveringMap.monodromy_refl]
      rfl
    have hstep := hperiod γ.symm (hp.isCoveringMap.monodromy a.asHom e₁) e₁
    rw [hback] at hstep
    have hloop := hperiod a.asHom e₁ e
    rw [← hhom, hL, hmove]
    rw [sub_eq_iff_eq_add.mp hstep,← hloop]
    abel
  · intro L' hL'
    apply AddMonoidHom.ext
    intro z
    obtain ⟨a, ha⟩ := (isAbelianization_hurewicz y₀).surjective (Multiplicative.ofAdd z)
    have heq := congrArg Multiplicative.toAdd ha
    change (hurewicz y₀ a).toAdd = z at heq
    rw [← heq, hL, hL' y₀ e₀ a]

end ComplexGeometry
