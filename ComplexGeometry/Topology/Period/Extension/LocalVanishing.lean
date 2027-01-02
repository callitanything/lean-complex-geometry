module

public import ComplexGeometry.Topology.Period.Cocycle.PeriodPrimitives
import ComplexGeometry.Topology.Period.Cocycle.PeriodPrimitive
import ComplexGeometry.Topology.Period.Path.LocalPeriod

/-!
# Extension of a covering period by local vanishing
-/

@[expose] public noncomputable section

open Function Set Filter
open scoped Topology

namespace ComplexGeometry

variable {R : Type*} [AddCommGroup R]

variable {X T : Type*} [TopologicalSpace X] [TopologicalSpace T] {U : Set X}
  {p : T → U} {u : T → R} {G : Type*} [Group G] [MulAction G T]
  {L : FirstHomology U →+ R}

/-- Every sufficiently small loop in the subset has period zero,
including loops near a point of its frontier. -/
def LocallyZeroPeriod (U : Set X) (L : FirstHomology U →+ R) : Prop :=
  ∀ x : X, ∃ V ∈ 𝓝 x, ∀ z : U, ∀ γ : Path z z, (∀ t, (γ t).val ∈ V) →
    L (hurewicz z (.of (.mk γ))).toAdd = 0

namespace IsCoverPeriod

variable (hp : IsQuotientCoveringMap p G) (hl : IsCoverPeriod hp.isCoveringMap u L)
  (hu : ∀ g : G, ∃ r : R, ∀ t, u (g • t) = r + u t)
  (h : HasConnectedTrace U)

include hp hl hu h in
theorem exists_primitives [LocallyPathConnectedSpace U] (hz : LocallyZeroPeriod U L) :
    Nonempty (PeriodPrimitives p u) := by
  choose V hV hL using hz
  choose W ho hm hw hc using fun x ↦ h x (V x) (hV x)
  have he (i : X) := hl.exists_primitive hp hu ((ho i).preimage continuous_subtypeVal)
    (hc i) (fun z γ hγ ↦ hL i z γ (fun t ↦ hw i (hγ t)))
  choose f hf using he
  exact ⟨⟨W, ho, hm, f, hf⟩⟩

include hp hl hu h in
/-- The extension is a character of integral singular homology. -/
theorem exists_extension_cocycle [PathConnectedSpace X] [PathConnectedSpace U]
    [LocallyPathConnectedSpace U] (hz : LocallyZeroPeriod U L) :
    ∃ (D : PeriodCocycle X R) (b : X → R) (M : FirstHomology X →+ R),
      IsCoverPeriod D.quotient.isCoveringMap (D.potential b) M ∧
      M.comp (FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X))) = L := by
  obtain ⟨D⟩ := hl.exists_primitives hp hu h hz
  obtain ⟨M, hM, _⟩ := (D.cocycle h hp).exists_period D.initial
  let i : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  obtain ⟨z⟩ := (inferInstance : Nonempty U)
  obtain ⟨t, ht⟩ := hp.surjective z
  refine ⟨_, _, M, hM, ?_⟩
  ext a
  obtain ⟨b, hb⟩ := (isAbelianization_hurewicz z).surjective (.ofAdd a)
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective b.toPath
  have hb' : FundamentalGroup.fromPath (.mk γ) = b := congrArg FundamentalGroup.fromPath hγ
  have ha : (hurewicz z (.of (.mk γ))).toAdd = a :=
    congrArg Multiplicative.toAdd ((congrArg (hurewicz z) hb').trans hb)
  obtain ⟨Γ, hΓ, _⟩ := hp.isCoveringMap.exists_path_lifts γ.toContinuousMap t (γ.source.trans ht.symm)
  have he : (i ∘ p) ∘ Γ = γ.map i.continuous := funext fun s ↦ congrArg i (congrFun hΓ s)
  rw [← ha, AddMonoidHom.comp_apply, hurewicz_map, hl.evaluate γ Γ hΓ]
  exact hM.evaluate_local (D.cocycle h hp).quotient.surjective
    (q := i ∘ p) (D.compatible h hp) (γ.map i.continuous) Γ he

include hp hl hu h in
theorem exists_extension [PathConnectedSpace X] [PathConnectedSpace U]
    [LocallyPathConnectedSpace U] (hz : LocallyZeroPeriod U L) :
    ∃ M : FirstHomology X →+ R, M.comp (FirstHomology.map
      (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X))) = L := by
  obtain ⟨_, _, M, _, he⟩ := hl.exists_extension_cocycle hp hu h hz
  exact ⟨M, he⟩

end IsCoverPeriod

end ComplexGeometry
