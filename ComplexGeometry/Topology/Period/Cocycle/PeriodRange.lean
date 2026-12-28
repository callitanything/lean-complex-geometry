module

public import ComplexGeometry.Topology.Period.Character.PeriodEvaluation

/-!
# The period group of a potential on a connected regular cover
-/

public section

open Function Set

namespace ComplexGeometry.IsCoverPeriod

variable {X Y G R : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
  [MulAction G Y] [AddCommGroup R] {p : Y → X} {L : FirstHomology X →+ R}
  {u : Y → R} (hp : IsQuotientCoveringMap p G)
  (h : IsCoverPeriod hp.isCoveringMap u L)

include h

theorem orbit_mem_range [PathConnectedSpace Y] (y : Y) (g : G) :
    u (g • y) - u y ∈ L.range := by
  let a := PathConnectedSpace.somePath y (g • y)
  let γ : Path (p y) (p y) :=
    { toFun := p ∘ a
      continuous_toFun := hp.continuous.comp a.continuous
      source' := congrArg p a.source
      target' := (congrArg p a.target).trans (hp.map_smul g) }
  refine ⟨(hurewicz (p y) (.of (.mk γ))).toAdd,?_⟩
  rw [h.evaluate γ a.toContinuousMap rfl]
  exact congrArg₂ (· - ·) (congrArg u a.target) (congrArg u a.source)

theorem mem_range_iff_orbit [PathConnectedSpace Y] (y : Y) (r : R) :
    r ∈ L.range ↔ ∃ g : G, u (g • y) - u y = r := by
  have : PathConnectedSpace X := hp.surjective.pathConnectedSpace hp.continuous
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨a,ha⟩ := (isAbelianization_hurewicz (p y)).surjective (.ofAdd b)
    rw [← show (hurewicz (p y) a).toAdd = b from congrArg Multiplicative.toAdd ha]
    let z : ↥(p ⁻¹' {p y}) := ⟨y,rfl⟩
    refine ⟨(hp.fundamentalGroupToMulOpposite z a).unop,?_⟩
    rw [h (p y) z]
    change u ((hp.fundamentalGroupToMulOpposite z a).unop • z.val) - u z.val = _
    rw [hp.unop_fundamentalGroupToMulOpposite_smul]
  · rintro ⟨g,rfl⟩
    exact h.orbit_mem_range hp y g

end ComplexGeometry.IsCoverPeriod
