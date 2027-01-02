module

public import ComplexGeometry.Surface.EllipticBundle.Adapted
import ComplexGeometry.Manifold.Quotient.PartialQuotient
public import ComplexGeometry.Surface.EllipticBundle.Basic
import ComplexGeometry.Manifold.Product.ProductCharts

/-!
# Holomorphic elliptic bundles from local coordinates on the universal cover
-/

public section

open Function Set Filter
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

theorem hasEllipticBundle_of_sheared_periods
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace Y] [ChartedSpace E Y]
    (B F : Submodule ℤ ℂ) [DiscreteTopology B] [DiscreteTopology F]
    [IsZLattice ℝ B] [IsZLattice ℝ F] {P : ℂ × ℂ → Y} (hs : Surjective P)
    (j : E ≃L[ℂ] ℂ × ℂ)
    (hP : ∀ u : ℂ, ∃ b : ℂ → ℂ, ∀ᶠ z in 𝓝 u, ∀ w : ℂ,
      IsCoverCoordinate P (EllipticCoordinates.shear j b) (z, w))
    (hh : ∀ x y, P x = P y → x.1 - y.1 ∈ B)
    (hi : ∀ v ∈ B, Periodic (sliceImage P) v)
    (hk : ∀ u z w, P (u, z) = P (u, w) ↔ z - w ∈ F) :
    HasEllipticBundle E Y := by
  classical
  let q := translationProjection B
  let r := translationProjection F
  have hq := isLocalDiffeomorph_translationProjection B
  have hr := isLocalDiffeomorph_translationProjection F
  obtain ⟨a, ha⟩ := hs.hasRightInverse
  let f : Y → EllipticQuotient B := fun y ↦ q (a y).1
  have hf (x : ℂ × ℂ) : f (P x) = q x.1 :=
    (translationProjection_eq_iff B).mpr (hh _ _ (ha (P x)))
  have hlocal (u : ℂ) : ∃ (V : Set ℂ) (b : ℂ → ℂ), IsOpen V ∧ u ∈ V ∧
      ∀ z ∈ V, ∀ w : ℂ,
        IsLocalDiffeomorphAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞
          (fun x : ℂ × ℂ ↦ P (x.1, x.2 - b x.1)) (z, w) := by
    obtain ⟨b, hb⟩ := hP u
    obtain ⟨V, hVsub, hV, hu⟩ := mem_nhds_iff.mp hb
    refine ⟨V, b, hV, hu, ?_⟩
    intro z hz w
    let e := EllipticCoordinates.shear j b
    let x : ℂ × ℂ := (z, w - b z)
    have hx := (hVsub hz (w - b z)).chart
    have hex : e x = j.symm (z, w) := by
      simp [e, x, EllipticCoordinates.shear]
    have hd := (j.symm.toDiffeomorph.isLocalDiffeomorph (z, w)).comp _ _ (hex ▸ hx)
    convert hd using 1
    funext t
    simp [EllipticCoordinates.shear]
  refine ⟨B, F, inferInstance, inferInstance, inferInstance, inferInstance, f, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro y
    obtain ⟨⟨u, w⟩, hy⟩ := hs y
    obtain ⟨V, b, hV, hu, hQ⟩ := hlocal u
    let Q : ℂ × ℂ → Y := fun x ↦ P (x.1, x.2 - b x.1)
    let x : ℂ × ℂ := (u, w + b u)
    have hx : Q x = y := by simpa [Q, x] using hy
    have hd := hQ u hu (w + b u)
    have hcomp : f ∘ Q = q ∘ Prod.fst := by
      funext z
      exact hf _
    have hsmooth : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) ∞ (f ∘ Q) x := by
      rw [hcomp]
      exact (hq.contMDiff.comp contDiff_fst.contMDiff).contMDiffAt
    have hg := hsmooth.comp_of_eq hd.contMDiffAt_localInverse
      (hd.localInverse_left_inv hd.localInverse_mem_target)
    have hg' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ f (Q x) := by
      apply hg.congr_of_eventuallyEq
      filter_upwards [hd.localInverse_open_source.mem_nhds hd.localInverse_mem_source] with z hz
      change f z = f (Q (hd.localInverse z))
      rw [show Q (hd.localInverse z) = z from hd.localInverse_right_inv hz]
    exact hx ▸ hg'
  · intro z
    obtain ⟨u, rfl⟩ := Quotient.mk_surjective z
    exact ⟨P (u, 0), hf _⟩
  · intro z
    obtain ⟨u, rfl⟩ := Quotient.mk_surjective z
    obtain ⟨V₀, hV₀, hu₀, hinj⟩ := hq.isLocalHomeomorph.isLocallyInjective u
    obtain ⟨V₁, b, hV₁, hu₁, hQ⟩ := hlocal u
    let V := V₀ ∩ V₁
    have hV : IsOpen V := hV₀.inter hV₁
    have hu : u ∈ V := ⟨hu₀, hu₁⟩
    let S := V ×ˢ (univ : Set ℂ)
    let Q : ℂ × ℂ → Y := fun x ↦ P (x.1, x.2 - b x.1)
    have hS : IsOpen S := hV.prod isOpen_univ
    have hne : S.Nonempty := ⟨(u, 0), hu, mem_univ _⟩
    have hrel : ∀ x ∈ S, ∀ y ∈ S, Q x = Q y ↔ Prod.map q r x = Prod.map q r y := by
      rintro ⟨v, z⟩ ⟨hv, _⟩ ⟨w, t⟩ ⟨hw, _⟩
      constructor
      · intro h
        have hvw : v = w := hinj hv.1 hw.1 ((translationProjection_eq_iff B).mpr (hh _ _ h))
        subst w
        change (q v, r z) = (q v, r t)
        refine Prod.ext ?_ ?_
        · rfl
        · apply (translationProjection_eq_iff F).mpr
          have ht := (hk v (z - b v) (t - b v)).mp h
          simpa only [sub_sub_sub_cancel_right] using ht
      · intro h
        have hvw : v = w := hinj hv.1 hw.1 (congrArg Prod.fst h)
        subst w
        apply (hk v (z - b v) (t - b v)).mpr
        have ht := (translationProjection_eq_iff F).mp (congrArg Prod.snd h)
        simpa only [sub_sub_sub_cancel_right] using ht
    obtain ⟨e, h₁, h₂, h₃⟩ := exists_partialDiffeomorph_of_same_fibers_on (π := Q) (p := Prod.map q r) (s := S)
      (fun x hx ↦ hQ x.1 hx.1.2 x.2)
      (fun x _ ↦ isLocalDiffeomorph_prod_domain hq hr x) hS hne hrel
    refine ⟨q '' V, hq.isOpenMap V hV, mem_image_of_mem q hu, e, ?_, ?_, ?_⟩
    · rw [h₁]
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.1, hx.1, (hf (x.1, x.2 - b x.1)).symm⟩
      · rintro ⟨v, hv, hvq⟩
        obtain ⟨⟨w, t⟩, rfl⟩ := hs y
        have hdiff : v - w ∈ B := (translationProjection_eq_iff B).mp (hvq.trans (hf (w, t)))
        have hslice : P (w, t) ∈ sliceImage P v := by
          have hh' := hi (v - w) hdiff w
          rw [add_sub_cancel] at hh'
          rw [hh']
          exact ⟨t, rfl⟩
        obtain ⟨c, hc⟩ := hslice
        exact ⟨(v, c + b v), ⟨hv, mem_univ _⟩, by simpa [Q] using hc⟩
    · rw [h₂]
      have hrange : range r = univ := Quotient.mk_surjective.range_eq
      change Prod.map q r '' (V ×ˢ univ) = (q '' V) ×ˢ univ
      rw [prodMap_image_prod, image_univ, hrange]
    · rw [h₁]
      rintro _ ⟨x, hx, rfl⟩
      rw [h₃ x hx, hf]
      rfl

end ComplexGeometry
