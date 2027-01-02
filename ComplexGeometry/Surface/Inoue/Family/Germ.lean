module

public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.RealUpperAffine
public import ComplexGeometry.Surface.Inoue.Basic

/-!
# The horizontal coordinate as a germ on an Inoue surface

All quotient presentations can be used for testing a germ. Hence two
coordinates constructed using unrelated coverings can be compared on
a single fixed presentation of the surface.
-/

@[expose] public noncomputable section

open Function Filter Set
open scoped Manifold Topology ContDiff

namespace ComplexGeometry

open RealUpperAffine

/-- A germ which, in every Inoue presentation, is a positive real
affine transform of the first coordinate. -/
def IsInoueGerm (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    {X : Type*} [TopologicalSpace X] [ChartedSpace F X] (f : X → ℂ) (x : X) : Prop :=
  ∀ ⦃H : Subgroup UpperAffine⦄ ⦃q : InouePlane → X⦄, IsInoueGroup H →
    IsQuotientCoveringMap q H → IsLocalDiffeomorph 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,F) ∞ q →
    ∀ z, q z = x → ∃ a : RealUpperAffine, ∀ᶠ y in 𝓝 z, f (q y) = a.act y.val.1

namespace IsInoueGerm

variable {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace F X] {f g : X → ℂ} {x : X}

theorem congr (h : IsInoueGerm F f x) (he : f =ᶠ[𝓝 x] g) : IsInoueGerm F g x := by
  intro H q hH hq hd z hz
  obtain ⟨a,ha⟩ := h hH hq hd z hz
  rw [← hz] at he
  exact ⟨a,(ha.and (hq.continuous.continuousAt.eventually he)).mono
    fun _ hy ↦ hy.2.symm.trans hy.1⟩

theorem comp {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace Y] [ChartedSpace E Y] (e : Y ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,F)⟯ X) {y : Y}
    (h : IsInoueGerm F f (e y)) : IsInoueGerm E (f ∘ e) y := by
  intro H q hH hq hd z hz
  have hq' : IsQuotientCoveringMap (e ∘ q) H :=
    { toIsQuotientMap := e.toHomeomorph.isQuotientMap.comp hq.toIsQuotientMap
      continuous_const_smul := hq.continuous_const_smul
      apply_eq_iff_mem_orbit := e.injective.eq_iff.trans hq.apply_eq_iff_mem_orbit
      disjoint := hq.disjoint }
  exact h hH hq' (fun x ↦ (hd x).comp _ _ (e.isLocalDiffeomorph _)) z (congrArg e hz)

variable (hX : IsInoueSurface F X)
include hX

theorem pos (h : IsInoueGerm F f x) : 0 < (f x).im := by
  obtain ⟨_,H,q,hH,hq,hd⟩ := hX
  obtain ⟨z,hz⟩ := hq.surjective x
  obtain ⟨a,ha⟩ := h hH hq hd z hz
  rw [← hz,ha.self_of_nhds,act_im]
  exact mul_pos a.pos (InouePlane.height_pos z)

theorem map_nhds_eq (h : IsInoueGerm F f x) : map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨_,H,q,hH,hq,hd⟩ := hX
  obtain ⟨z,hz⟩ := hq.surjective x
  obtain ⟨a,ha⟩ := h hH hq hd z hz
  let u : InouePlane → ℂ := fun y ↦ a.act y.val.1
  have ho : IsOpenMap u :=
    (Homeomorph.addRight (a.b : ℂ)).isOpenMap.comp
      ((Homeomorph.mulLeft₀ (a.a : ℂ) (Complex.ofReal_ne_zero.mpr a.pos.ne')).isOpenMap.comp
        (isOpenMap_fst.comp inoueDomain.isOpen.isOpenMap_subtypeVal))
  have hc : Continuous u := (continuous_const.mul continuous_subtypeVal.fst).add continuous_const
  rw [← hz,← hq.isCoveringMap.isLocalHomeomorph.map_nhds_eq z,map_map,
    map_congr (show f ∘ q =ᶠ[𝓝 z] u from ha),ho.map_nhds_eq hc.continuousAt,ha.self_of_nhds]

theorem nonconstant (h : IsInoueGerm F f x) : ¬ ∀ᶠ y in 𝓝 x, f y = f x := by
  intro hh
  have he : ∀ᶠ z in 𝓝 (f x), z = f x := by rw [← h.map_nhds_eq hX]; exact hh
  obtain ⟨z,hz,hn⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {f x}ᶜ))).exists
  exact hn hz

theorem transition (h : IsInoueGerm F f x) (h' : IsInoueGerm F g x) :
    ∃ a : RealUpperAffine, ∀ᶠ y in 𝓝 x, f y = a.act (g y) := by
  obtain ⟨_,H,q,hH,hq,hd⟩ := hX
  obtain ⟨z,hz⟩ := hq.surjective x
  obtain ⟨a,ha⟩ := h hH hq hd z hz
  obtain ⟨b,hb⟩ := h' hH hq hd z hz
  refine ⟨a * b⁻¹,?_⟩
  rw [← hz,← hq.isCoveringMap.isLocalHomeomorph.map_nhds_eq z,eventually_map]
  filter_upwards [ha,hb] with y hy hy'
  rw [hy,hy',← act_mul,inv_mul_cancel_right]

end IsInoueGerm

end ComplexGeometry
