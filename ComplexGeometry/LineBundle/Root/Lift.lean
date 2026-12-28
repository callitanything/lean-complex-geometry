module

public import ComplexGeometry.LineBundle.Root.Local

/-!
# Holomorphic lifts to a space of roots

The source and target of the original map may have different dimensions.
Continuity is imposed in the total space of the line, never on its
preferred-frame scalar alone.
-/

@[expose] public noncomputable section

open Bundle Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

theorem contMDiff_of_continuous_lift
    {𝕜 E F X Y Z : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [TopologicalSpace X] [ChartedSpace F X] [TopologicalSpace Y] [ChartedSpace E Y]
    [TopologicalSpace Z] [ChartedSpace E Z] {p : Y → Z} {f : X → Z} {u : X → Y}
    (hp : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ p)
    (hf : ContMDiff 𝓘(𝕜, F) 𝓘(𝕜, E) ∞ f) (hu : Continuous u) (he : p ∘ u = f) :
    ContMDiff 𝓘(𝕜, F) 𝓘(𝕜, E) ∞ u := by
  subst f
  intro x
  have hi := (hp (u x)).localInverse_isLocalDiffeomorphAt.contMDiffAt
  have h := hi.comp x (hf x)
  apply h.congr_of_eventuallyEq
  filter_upwards [hu.continuousAt.preimage_mem_nhds
    ((hp (u x)).localInverse.open_target.mem_nhds (hp (u x)).localInverse_mem_target)] with y hy
  exact ((hp (u x)).localInverse_left_inv hy).symm

namespace LineCocycle.Root

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {n : ℕ}
  {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}

variable {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace F X] {f : X → M}
  (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ f)

/-- Evaluate a section of the pullback solving the root equation. -/
def lift (t : (L.pullback hf).sections) (ht : ∀ x, t.val x ^ n = s.val (f x)) :
    X → L.Root s hn hs := fun x ↦ ⟨f x, t.val x, ht x⟩

variable (t : (L.pullback hf).sections) (ht : ∀ x, t.val x ^ n = s.val (f x))

@[simp]
theorem base_lift (x : X) : (lift (hn := hn) (hs := hs) hf t ht x).base = f x := by
  rfl

@[simp]
theorem value_lift (x : X) : (lift (hn := hn) (hs := hs) hf t ht x).value = t.val x := by
  rfl

theorem continuous_lift : Continuous (lift (hn := hn) (hs := hs) hf t ht) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (continuousAt_iff (i := L.indexAt (f x)) (L.mem_domain (f x))).mpr
  refine ⟨hf.continuous.continuousAt, ?_⟩
  have h := (t.property (L.indexAt (f x)) x (L.mem_domain (f x))).contMDiffAt
    (((L.pullback hf).domain (L.indexAt (f x))).isOpen.mem_nhds (L.mem_domain (f x)))
  exact h.continuousAt

variable [IsManifold 𝓘(ℂ, E) ∞ M]

theorem contMDiff_lift :
    ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (lift (hn := hn) (hs := hs) hf t ht) := by
  exact contMDiff_of_continuous_lift isLocalDiffeomorph_base hf (continuous_lift hf t ht) rfl

/-- Continuous lifts are exactly holomorphic solutions on the source. -/
def liftEquiv :
    {v : X → L.Root s hn hs // Continuous v ∧ base ∘ v = f} ≃
      {u : (L.pullback hf).sections // ∀ x, u.val x ^ n = s.val (f x)} where
  toFun v := ⟨⟨fun x ↦ (v.val x).value, by
    have hv := contMDiff_of_continuous_lift isLocalDiffeomorph_base hf v.property.1 v.property.2
    let h := (L.pullback (isLocalDiffeomorph_base (s := s) (hn := hn) (hs := hs)).contMDiff).pullbackSections hv tautological
    have hval : h.val = fun x ↦ (v.val x).value := by
      funext x
      simp only [h, LineCocycle.pullbackSections_apply, tautological_apply]
    have hh : (fun x ↦ (v.val x).value) ∈
        ((L.pullback (isLocalDiffeomorph_base (s := s) (hn := hn) (hs := hs)).contMDiff).pullback hv).sections := hval ▸ h.property
    simpa only [LineCocycle.pullback_comp, v.property.2] using hh
  ⟩, by
    intro x
    have he := congr_fun v.property.2 x
    simpa only [Function.comp_apply, ← he] using (v.val x).equation
  ⟩
  invFun u := ⟨lift hf u.val u.property, continuous_lift hf u.val u.property, rfl⟩
  left_inv := by
    intro v
    apply Subtype.ext
    funext x
    apply Root.ext
    · exact (congr_fun v.property.2 x).symm
    · rfl
  right_inv := by
    intro u
    apply Subtype.ext
    apply Subtype.ext
    rfl

theorem isTrivial_pullback_of_lift (v : X → L.Root s hn hs) (hv : Continuous v)
    (he : base ∘ v = f) : (L.pullback hf).IsTrivial := by
  refine ⟨(liftEquiv (hn := hn) (hs := hs) hf ⟨v, hv, he⟩).val, ?_⟩
  intro x
  exact value_ne_zero (v x)

end LineCocycle.Root

end ComplexGeometry
