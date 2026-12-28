module

public import ComplexGeometry.Topology.Period.Character.PeriodEvaluation
import ComplexGeometry.Topology.Map.LocalHomeomorphism.LocalCovering
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Local primitives of a covering potential
-/

public section

open Function Set Filter
open scoped Topology

namespace ComplexGeometry

variable {R : Type*} [AddCommGroup R]

variable {U T G : Type*} [TopologicalSpace U] [TopologicalSpace T] [Group G] [MulAction G T]
  {p : T → U} {u : T → R} {L : FirstHomology U →+ R}

/-- On a path-connected open set on which the character vanishes on
loops, the potential differs locally from a single function on the base
by additive constants. -/
theorem IsCoverPeriod.exists_primitive [LocallyPathConnectedSpace U]
    (hp : IsQuotientCoveringMap p G) (hl : IsCoverPeriod hp.isCoveringMap u L)
    (hu : ∀ g : G, ∃ r : R, ∀ t, u (g • t) = r + u t)
    {V : Set U} (ho : IsOpen V) (hc : IsPathConnected V)
    (hv : ∀ x : U, ∀ γ : Path x x, (∀ s, γ s ∈ V) →
      L (hurewicz x (.of (.mk γ))).toAdd = 0) :
    ∃ f : U → R, ∀ t, p t ∈ V → ∃ r : R, ∀ᶠ y in 𝓝 t, u y = r + f (p y) := by
  classical
  let : LocallyPathConnectedSpace T := locallyPathConnectedSpace_of_localHomeomorph hp.isCoveringMap.isLocalHomeomorph
  obtain ⟨y₀, hy₀⟩ := hc.nonempty
  obtain ⟨t₀, ht₀⟩ := hp.surjective y₀
  let : Nonempty T := ⟨t₀⟩
  let D : Set T := p ⁻¹' V
  have hD : IsOpen D := ho.preimage hp.continuous
  have htD : t₀ ∈ D := by change p t₀ ∈ V; rw [ht₀]; exact hy₀
  let W : Set T := pathComponentIn D t₀
  have hWopen : IsOpen W := hD.pathComponentIn t₀
  have hWconn : IsPathConnected W := isPathConnected_pathComponentIn htD
  have hWsurj (y : U) (hy : y ∈ V) : ∃ t ∈ W, p t = y := by
    let j := hc.joinedIn y₀ hy₀ y hy
    let γ := j.somePath
    obtain ⟨Γ, hΓ, hΓ0⟩ := hp.isCoveringMap.exists_path_lifts γ.toContinuousMap t₀
      (γ.source.trans ht₀.symm)
    let t := Γ 1
    have ht : p t = y := (congrFun hΓ 1).trans γ.target
    have hj : JoinedIn D t₀ t := by
      refine ⟨⟨Γ, hΓ0, rfl⟩, ?_⟩
      intro s
      change p (Γ s) ∈ V
      have heq : p (Γ s) = γ s := congrFun hΓ s
      rw [heq]
      exact j.somePath_mem s
    exact ⟨t, hj, ht⟩
  have hWeq (s t : T) (hs : s ∈ W) (ht : t ∈ W) (hst : p s = p t) : u s = u t := by
    let j := hWconn.joinedIn s hs t ht
    let Γ := j.somePath
    let γ : Path (p s) (p s) := (Γ.map hp.continuous).cast rfl hst
    have hγ : ∀ a, γ a ∈ V := by
      intro a
      change p (Γ a) ∈ V
      have hΓa : Γ a ∈ D := pathComponentIn_subset (j.somePath_mem a)
      exact hΓa
    have he : p ∘ Γ.toContinuousMap = γ := by funext a; rfl
    have hh := hl.evaluate γ Γ.toContinuousMap he
    rw [hv (p s) γ hγ] at hh
    change 0 = u (Γ 1) - u (Γ 0) at hh
    rw [Γ.target, Γ.source] at hh
    exact (sub_eq_zero.mp hh.symm).symm
  let f : U → R := fun y ↦ u (invFunOn p W y)
  have hf (t : T) (ht : t ∈ W) : f (p t) = u t := by
    have hh := invFunOn_pos (f := p) (s := W) ⟨t, ht, rfl⟩
    exact hWeq _ _ hh.1 ht hh.2
  refine ⟨f, ?_⟩
  intro t ht
  obtain ⟨s, hs, hst⟩ := hWsurj (p t) ht
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (hp.apply_eq_iff_mem_orbit.mp hst.symm)
  obtain ⟨r, hr⟩ := hu g
  have hginv : g⁻¹ • t = s := by rw [← hg, inv_smul_smul]
  have hnear : ∀ᶠ y in 𝓝 t, g⁻¹ • y ∈ W := by
    apply (hp.toContinuousConstSMul.continuous_const_smul g⁻¹).continuousAt
      (hWopen.mem_nhds (hginv ▸ hs))
  refine ⟨r, ?_⟩
  filter_upwards [hnear] with y hy
  have hh := hr (g⁻¹ • y)
  rw [smul_inv_smul] at hh
  rw [hh, ← hf (g⁻¹ • y) hy, hp.map_smul]

end ComplexGeometry
