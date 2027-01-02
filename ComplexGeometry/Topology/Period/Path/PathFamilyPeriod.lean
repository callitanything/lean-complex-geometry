module

public import ComplexGeometry.Topology.Period.Cocycle.PeriodPotential
import ComplexGeometry.Topology.Period.Path.LocalPeriod
import Mathlib.Tactic.ContinuousFunctionalCalculus

/-!
# Testing periods on a continuous family of paths

For each point of a parameter space there is an auxiliary space containing
a path from a fixed origin to that point. Locally one can make these paths
continuous in the parameter after mapping to the target. No global choice
of continuously varying paths is needed.
-/

public section

open Function Set Filter
open scoped Topology

namespace ComplexGeometry

variable {R : Type*} [AddCommGroup R]

variable {X T G Y : Type*} [TopologicalSpace X] [TopologicalSpace T]
  [Group G] [MulAction G T] [TopologicalSpace Y] {p : T → X} {u : T → R}
  {L : FirstHomology X →+ R}

/-- Two paths in the same test space give the same terminal value of
the potential when lifted from the same point. -/
theorem IsCoverPeriod.eq_of_lifts {hp : IsCoveringMap p} (hl : IsCoverPeriod hp u L)
    (f : C(Y, X)) {a b : Y} (hz : ∀ γ : Path b b,
      L (hurewicz (f b) (.of (.mk (γ.map f.continuous)))).toAdd = 0)
    (γ δ : Path a b) (Γ Δ : C(unitInterval, T))
    (hγ : p ∘ Γ = f ∘ γ) (hδ : p ∘ Δ = f ∘ δ) (h0 : Γ 0 = Δ 0) :
    u (Γ 1) = u (Δ 1) := by
  let α : Path (Γ 0) (Γ 1) := ⟨Γ, rfl, rfl⟩
  let β : Path (Γ 0) (Δ 1) := ⟨Δ, h0.symm, rfl⟩
  let ε := γ.symm.trans δ
  let Λ := α.symm.trans β
  have he : p ∘ Λ.toContinuousMap = ε.map f.continuous := by
    funext t
    simp only [Λ, ε, Path.coe_toContinuousMap, Function.comp_apply, Path.map_coe,
      Path.trans_apply, Path.symm_apply]
    split
    · exact congrFun hγ _
    · exact congrFun hδ _
  have hh := hl.evaluate (ε.map f.continuous) Λ.toContinuousMap he
  rw [hz ε] at hh
  change 0 = u (Λ 1) - u (Λ 0) at hh
  rw [Λ.target, Λ.source] at hh
  exact (sub_eq_zero.mp hh.symm).symm

/-- Local continuous lifts at which the potential takes a specified
value yield a primitive on the whole parameter space. -/
theorem IsCoverPeriod.zero_of_local_lifts (hp : IsQuotientCoveringMap p G)
    (hl : IsCoverPeriod hp.isCoveringMap u L)
    (hu : ∀ g : G, ∃ r : R, ∀ t, u (g • t) = r + u t)
    (i : C(Y, X)) (v : Y → R)
    (hb : ∀ y, ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧ ∃ b : C(W, T),
      ∀ w, p (b w) = i w.val ∧ u (b w) = v w.val)
    (y : Y) (γ : Path y y) :
    L (hurewicz (i y) (.of (.mk (γ.map i.continuous)))).toAdd = 0 := by
  have hd (t : T) (z : Y) (ht : p t = i z) : ∃ r : R,
      ∀ᶠ ab : T × Y in 𝓝 (t, z), p ab.1 = i ab.2 → u ab.1 = r + v ab.2 := by
    obtain ⟨W, ho, hz, b, he⟩ := hb z
    let w : W := ⟨z, hz⟩
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
      (hp.apply_eq_iff_mem_orbit.mp (ht.trans (he w).1.symm))
    obtain ⟨r, hr⟩ := hu g
    obtain ⟨V, hV, htv, hinj⟩ := hp.isCoveringMap.isLocalHomeomorph.isLocallyInjective t
    let D := (fun w' : W ↦ g • b w') ⁻¹' V
    have hD : IsOpen D := hV.preimage ((hp.continuous_const_smul g).comp b.continuous)
    have hw : w ∈ D := by change g • b w ∈ V; rwa [hg]
    refine ⟨r, ?_⟩
    filter_upwards [prod_mem_nhds (hV.mem_nhds htv)
      ((ho.isOpenMap_subtypeVal _ hD).mem_nhds (show z ∈ Subtype.val '' D from ⟨w, hw, rfl⟩))]
      with ab hab
    intro hab'
    obtain ⟨z', hz', he'⟩ := hab.2
    have h : ab.1 = g • b z' := hinj hab.1 hz'
      (hab'.trans ((congrArg i he').symm.trans ((he z').1.symm.trans (hp.map_smul g).symm)))
    rw [h, hr, (he z').2, he']
  rw [hl.evaluate_local hp.surjective (q := i) (v := v) hd (γ.map i.continuous)
    γ.toContinuousMap rfl]
  exact sub_eq_zero.mpr (congrArg v (γ.target.trans γ.source.symm))

theorem HasPeriodPotential.zero_of_path_families (h : HasPeriodPotential L)
    (i : C(Y, X)) (o : X) {D : Y → Type*} [∀ y, TopologicalSpace (D y)]
    (a b : ∀ y, D y) (f : ∀ y, C(D y, X))
    (ha : ∀ y, f y (a y) = o) (hb : ∀ y, f y (b y) = i y)
    (hz : ∀ y, ∀ γ : Path (b y) (b y),
      L (hurewicz (f y (b y)) (.of (.mk (γ.map (f y).continuous)))).toAdd = 0)
    (hd : ∀ y, ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧
      ∃ δ : ∀ z : W, Path (a z.val) (b z.val),
        Continuous (fun w : unitInterval × W ↦ f w.2.val (δ w.2 w.1)))
    (y : Y) (γ : Path y y) :
    L (hurewicz (i y) (.of (.mk (γ.map i.continuous)))).toAdd = 0 := by
  obtain ⟨T, _, G, _, _, p, hp, u, hl, hu⟩ := h
  obtain ⟨t, ht⟩ := hp.surjective o
  have hpath (z : Y) : Nonempty (Path (a z) (b z)) := by
    obtain ⟨W, _, hz', δ, _⟩ := hd z
    exact ⟨δ ⟨z, hz'⟩⟩
  let α (z : Y) := (hpath z).some
  choose Γ hΓ hΓ0 using fun z ↦ hp.isCoveringMap.exists_path_lifts
    ((f z).comp (α z).toContinuousMap) t
    ((congrArg (f z) (α z).source).trans ((ha z).trans ht.symm))
  let v (z : Y) := u (Γ z 1)
  refine hl.zero_of_local_lifts hp hu i v (fun x ↦ ?_) y γ
  obtain ⟨W, ho, hx, δ, hc⟩ := hd x
  let H : C(unitInterval × W, X) := ⟨_, hc⟩
  let s : C(W, T) := .const _ t
  have h0 (z : W) : H (0, z) = p (s z) :=
    (congrArg (f z.val) (δ z).source).trans ((ha z.val).trans ht.symm)
  let K := hp.isCoveringMap.liftHomotopy H s h0
  have hK : p ∘ K = H := hp.isCoveringMap.liftHomotopy_lifts H s h0
  refine ⟨W, ho, hx, ⟨fun z ↦ K (1, z), K.continuous.comp
    (continuous_const.prodMk continuous_id)⟩, fun z ↦ ⟨?_, ?_⟩⟩
  · exact (congrFun hK (1, z)).trans
      ((congrArg (f z.val) (δ z).target).trans (hb z.val))
  · let Δ : C(unitInterval, T) := ⟨fun r ↦ K (r, z), K.continuous.comp
      (continuous_id.prodMk continuous_const)⟩
    exact hl.eq_of_lifts (f z.val) (hz z.val) (δ z) (α z.val) Δ (Γ z.val)
      (funext fun r ↦ congrFun hK (r, z)) (hΓ z.val)
      ((hp.isCoveringMap.liftHomotopy_zero H s h0 z).trans (hΓ0 z.val).symm)

end ComplexGeometry
