module

import ComplexGeometry.Topology.Covering.Deck.CoverTower
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Covering.Quotient

/-!
# A quotient of a covering group as the deck group of an intermediate map
-/

public section

open Function

namespace ComplexGeometry

theorem exists_regular_factor_for_kernel {G B X Y Z : Type*} [Group G] [Group B]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [MulAction G X]
    [ConnectedSpace Z] [T2Space Z] {p : X → Y} {q : X → Z}
    (hp : IsQuotientCoveringMap p G)
    (χ : G →* B) (hs : Surjective χ) (hq : IsQuotientCoveringMap q χ.ker) :
    ∃ π : Z → Y, π ∘ q = p ∧ IsQuotientCoveringMap π (deck π) ∧
      ∃ e : deck π ≃* B, ∀ (g : G) (x : X), e.symm (χ g) • q x = q (g • x) := by
  classical
  let : ContinuousConstSMul G X := hp.toContinuousConstSMul
  let : IsCancelSMul G X := hp.isCancelSMul
  let r : Z → X := hq.surjective.hasRightInverse.choose
  have hr : RightInverse r q := hq.surjective.hasRightInverse.choose_spec
  have hqg (g : G) {x y : X} (hxy : q x = q y) : q (g • x) = q (g • y) := by
    obtain ⟨k, hk⟩ := MulAction.mem_orbit_iff.mp (hq.apply_eq_iff_mem_orbit.mp hxy)
    apply hq.apply_eq_iff_mem_orbit.mpr
    apply MulAction.mem_orbit_iff.mpr
    have hm : g * (k : G) * g⁻¹ ∈ χ.ker := Subgroup.Normal.conj_mem _ k.property g
    refine ⟨⟨g * (k : G) * g⁻¹, hm⟩, ?_⟩
    simpa [Subgroup.smul_def, mul_smul] using congrArg (fun z : X ↦ g • z) hk
  let π : Z → Y := fun z ↦ p (r z)
  have hπ (x : X) : π (q x) = p x := by
    have hh : q (r (q x)) = q x := hr (q x)
    obtain ⟨k, hk⟩ := MulAction.mem_orbit_iff.mp (hq.apply_eq_iff_mem_orbit.mp hh)
    change p (r (q x)) = p x
    rw [← hk]
    exact hp.map_smul k.val
  let F (g : G) (z : Z) : Z := q (g • r z)
  have hF (g : G) (x : X) : F g (q x) = q (g • x) :=
    hqg g (hr (q x))
  have hcont (g : G) : Continuous (F g) := by
    apply hq.toIsQuotientMap.continuous_iff.mpr
    have he : F g ∘ q = q ∘ (g • ·) := by funext x; exact hF g x
    rw [he]
    exact hq.continuous.comp (continuous_const_smul g)
  have hleft (g : G) : LeftInverse (F g⁻¹) (F g) := by
    intro z
    obtain ⟨x, rfl⟩ := hq.surjective z
    calc
      _ = F g⁻¹ (q (g • x)) := congrArg (F g⁻¹) (hF g x)
      _ = q (g⁻¹ • g • x) := hF g⁻¹ (g • x)
      _ = q x := by rw [inv_smul_smul]
  have hright (g : G) : RightInverse (F g⁻¹) (F g) := by
    intro z
    obtain ⟨x, rfl⟩ := hq.surjective z
    calc
      _ = F g (q (g⁻¹ • x)) := congrArg (F g) (hF g⁻¹ x)
      _ = q (g • g⁻¹ • x) := hF g (g⁻¹ • x)
      _ = q x := by rw [smul_inv_smul]
  let T (g : G) : Z ≃ₜ Z :=
    ⟨⟨F g, F g⁻¹, hleft g, hright g⟩, hcont g, hcont g⁻¹⟩
  have hdeck (g : G) : T g ∈ deck π := by
    funext z
    obtain ⟨x, rfl⟩ := hq.surjective z
    change π (F g (q x)) = π (q x)
    rw [hF, hπ, hπ, hp.map_smul]
  let D : G →* deck π :=
    { toFun := fun g ↦ ⟨T g, hdeck g⟩
      map_one' := by
        apply Subtype.ext
        ext z
        obtain ⟨x, rfl⟩ := hq.surjective z
        change F 1 (q x) = q x
        rw [hF, one_smul]
      map_mul' := by
        intro g j
        apply Subtype.ext
        ext z
        obtain ⟨x, rfl⟩ := hq.surjective z
        change F (g * j) (q x) = F g (F j (q x))
        rw [hF j x, hF g (j • x), hF (g * j) x, mul_smul] }
  have hfactor : π ∘ q = p := funext hπ
  have hlocal : IsLocalHomeomorph π := by
    have hh := IsLocalHomeomorphOn.of_comp_right (s := Set.univ)
      (hfactor ▸ hp.isLocalHomeomorph.isLocalHomeomorphOn) hq.isLocalHomeomorph.isLocalHomeomorphOn
    have hh' : IsLocalHomeomorphOn π Set.univ := by
      simpa [Set.image_univ, hq.surjective.range_eq] using hh
    exact fun z ↦ hh' z (Set.mem_univ z)
  have htrans : ∀ x y, π x = π y → ∃ g : deck π, g • x = y := by
    intro x y hxy
    obtain ⟨u, rfl⟩ := hq.surjective x
    obtain ⟨v, rfl⟩ := hq.surjective y
    rw [hπ, hπ] at hxy
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (hp.apply_eq_iff_mem_orbit.mp hxy.symm)
    refine ⟨D g, ?_⟩
    change F g (q u) = q v
    rw [hF, hg]
  have hπsurj : Surjective π := by
    intro y
    obtain ⟨x, hx⟩ := hp.surjective y
    exact ⟨q x, (hπ x).trans hx⟩
  have hc := isQuotientCoveringMap_of_deck_transitive hlocal hπsurj htrans
  refine ⟨π, hfactor, hc, ?_⟩
  let : IsCancelSMul (deck π) Z := hc.isCancelSMul
  let z₀ : Z := Classical.choice inferInstance
  obtain ⟨x₀, hx₀⟩ := hq.surjective z₀
  have hker : D.ker = χ.ker := by
    ext g
    change D g = 1 ↔ χ g = 1
    constructor
    · intro hg
      have heq : q (g • x₀) = q x₀ := by
        have hh := congrArg (fun d : deck π ↦ d • q x₀) hg
        change F g (q x₀) = q x₀ at hh
        rwa [hF] at hh
      obtain ⟨k, hk⟩ := MulAction.mem_orbit_iff.mp (hq.apply_eq_iff_mem_orbit.mp heq)
      have hgk : g = k.val := by
        apply IsCancelSMul.right_cancel _ _ x₀
        simpa [Subgroup.smul_def] using hk.symm
      rw [hgk]
      exact k.property
    · intro hg
      apply Subtype.ext
      ext z
      obtain ⟨x, rfl⟩ := hq.surjective z
      change F g (q x) = q x
      rw [hF]
      exact hq.map_smul (⟨g, hg⟩ : χ.ker)
  have hDsurj : Surjective D := by
    intro d
    have hh : p (r (d • q x₀)) = p x₀ := by
      change π (d • q x₀) = p x₀
      exact (deck.proj_smul d (q x₀)).trans (hπ x₀)
    have hpx : p (r (d • q x₀)) = p x₀ := hh
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (hp.apply_eq_iff_mem_orbit.mp hpx)
    refine ⟨g, ?_⟩
    apply IsCancelSMul.right_cancel _ _ (q x₀)
    change F g (q x₀) = d • q x₀
    rw [hF, hg, hr]
  let lift : B →* deck π := χ.liftOfSurjective hs ⟨D, hker.ge⟩
  have hlift (g : G) : lift (χ g) = D g := by
    have hh := (χ.liftOfSurjective hs).symm_apply_apply ⟨D, hker.ge⟩
    exact congrArg (fun t : {t : G →* deck π // χ.ker ≤ t.ker} ↦ t.val g) hh
  have hliftsurj : Surjective lift := by
    intro d
    obtain ⟨g, rfl⟩ := hDsurj d
    exact ⟨χ g, hlift g⟩
  have hliftinj : Injective lift := by
    apply (MonoidHom.ker_eq_bot_iff lift).mp
    ext b
    obtain ⟨g, rfl⟩ := hs b
    simp only [MonoidHom.mem_ker, Subgroup.mem_bot, hlift]
    change g ∈ D.ker ↔ g ∈ χ.ker
    rw [hker]
  let E : B ≃* deck π := MulEquiv.ofBijective lift ⟨hliftinj, hliftsurj⟩
  refine ⟨E.symm, ?_⟩
  intro g x
  change E (χ g) • q x = q (g • x)
  rw [show E (χ g) = D g from hlift g]
  exact hF g x

end ComplexGeometry
