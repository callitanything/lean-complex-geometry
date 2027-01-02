module

public import ComplexGeometry.Surface.Kodaira.Group.Data
import ComplexGeometry.Surface.EllipticBundle.Torus
import ComplexGeometry.Surface.Kodaira.Primary.PrimaryCriterion
import ComplexGeometry.Analysis.Jacobian.ConjugateJacobian
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Manifold.Canonical.Descent.CoverVolume
import ComplexGeometry.Surface.EllipticBundle.Order
import ComplexGeometry.Topology.Covering.Deck.CoverTower
import ComplexGeometry.Torus.FirstBetti
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Recognizing an elliptic bundle from affine periods
-/

@[expose] public section

open Function Set Module Filter
open scoped Manifold ContDiff

namespace ComplexGeometry.KodairaData

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y]

/-- A system of affine periods for a holomorphic projection from the plane squared. -/
structure IsPresentation (d : KodairaData) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [ChartedSpace E Y] (p : ℂ × ℂ → Y) : Prop where
  localDiffeomorph : IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ p
  surjective : Surjective p
  orbits : ∀ x y, p x = p y ↔ ∃ g : d.Shift, g • x = y

namespace IsPresentation

variable {d : KodairaData} {p : ℂ × ℂ → Y} (h : d.IsPresentation E p)

include h

theorem proj_smul (g : d.Shift) (x : ℂ × ℂ) : p (g • x) = p x :=
  ((h.orbits _ _).mpr ⟨g, rfl⟩).symm

theorem quotient : IsQuotientCoveringMap p d.Shift where
  toIsQuotientMap := h.localDiffeomorph.isOpenMap.isQuotientMap
    h.localDiffeomorph.isLocalHomeomorph.continuous h.surjective
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit {x y} := by rw [eq_comm, MulAction.mem_orbit_iff, h.orbits]
  disjoint x := by
    obtain ⟨U, hU, hx, hinj⟩ := h.localDiffeomorph.isLocalHomeomorph.isLocallyInjective x
    refine ⟨U, hU.mem_nhds hx, ?_⟩
    rintro g ⟨_, ⟨y, hy, rfl⟩, hgy⟩
    exact IsCancelSMul.right_cancel' g 1 y ((hinj hgy hy (h.proj_smul g y)).trans (one_smul _ _).symm)

theorem vertical_eq_iff (z w v : ℂ) : p (z, w) = p (z, v) ↔ w - v ∈ d.fiber := by
  rw [eq_comm, h.orbits]
  constructor
  · rintro ⟨g, he⟩
    have hu : g.u = 0 := Subtype.ext (by simpa [smul_apply] using congrArg Prod.fst he)
    have hv : v + g.v = w := by simpa [smul_apply, hu] using congrArg Prod.snd he
    have hm := g.mem
    rw [hu] at hm
    rw [← hv, add_sub_cancel_left]
    exact (d.fiber.sub_mem_iff_left d.q_zero).mp hm
  intro hv
  exact ⟨⟨0, w - v, d.fiber.sub_mem hv d.q_zero⟩, by simp [smul_apply]⟩

theorem bundle : HasEllipticBundle E Y := by
  apply hasEllipticBundle_of_periods d.base d.fiber h.localDiffeomorph h.surjective
    _ _ h.vertical_eq_iff
  · intro x y he
    obtain ⟨g, rfl⟩ := (h.orbits y x).mp he.symm
    simpa only [smul_apply, add_sub_cancel_left] using g.u.property
  intro u hu z
  let s := d.c * star u * z + d.q ⟨u, hu⟩
  have hs (w : ℂ) : p (z + u, w + s) = p (z, w) := h.proj_smul (d.lift ⟨u, hu⟩) (z, w)
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w - s, by simpa only [sub_add_cancel] using (hs (w - s)).symm⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w + s, hs w⟩

theorem fundamentalGroup (y : Y) : Nonempty (FundamentalGroup Y y ≃* d.Shift) :=
  nonempty_fundamentalGroup_equiv_of_quotient h.quotient y

variable [IsManifold 𝓘(ℂ, E) ∞ Y] [T2Space Y]

theorem canonicalOrder_eq_one (hE : finrank ℂ E = 2) : canonicalOrder E Y = 1 := by
  have : FiniteDimensional ℂ E := .of_finrank_pos (by rw [hE]; decide)
  obtain ⟨e⟩ : Nonempty (E ≃ₗ[ℂ] ℂ × ℂ) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simp [finrank_prod, hE])
  let j := e.toContinuousLinearEquiv
  have := h.bundle.compactSpace
  have := h.bundle.connectedSpace
  let χ : d.Shift →* ℂˣ := 1
  have : Finite χ.range := by
    unfold χ
    rw [MonoidHom.range_one]
    infer_instance
  suffices canonicalOrder E Y = orderOf χ by simpa [χ] using this
  refine canonicalOrder_eq_of_cover_coordinates h.quotient χ
    (fun _ : Unit ↦ j.symm.toEquiv) (fun x ↦ ⟨(), Eventually.of_forall fun z ↦ ?_⟩) ?_
  · exact ⟨j.symm.continuous.continuousAt, j.continuous.continuousAt,
      (j.toDiffeomorph.isLocalDiffeomorph _).comp _ _ (h.localDiffeomorph _)⟩
  intro g _ _ z hd
  change _ = (1 : ℂ)
  rw [← one_mul (1 : ℂ)]
  refine jacobian_triangular_coordinates j hd (b := g.u)
    (g := fun w ↦ d.c * star (g.u : ℂ) * w + g.v) ?_
  intro w
  change j (j.symm (g • j (j.symm w))) = _
  simp [smul_apply]

theorem primary_iff (hE : finrank ℂ E = 2) :
    IsPrimaryKodairaSurface E Y ↔ d.c ≠ 0 := by
  obtain ⟨e⟩ := h.fundamentalGroup (p 0)
  rw [h.bundle.isPrimaryKodairaSurface_iff (h.bundle.surface hE) (p 0),
    h.canonicalOrder_eq_one hE, e.isMulCommutative, d.commutative_iff, eq_self, true_and]

theorem torus_iff [FiniteDimensional ℂ E] (hE : finrank ℂ E = 2) :
    IsComplexTorus E Y ↔ d.c = 0 := by
  constructor
  · intro ht
    by_contra hc
    have hh := ((h.primary_iff hE).mpr hc).2.1
    rw [ht.firstBettiNumber_surface hE] at hh
    norm_num at hh
  intro hc
  rcases h.bundle.classification hE with hb|hp|ht
  · have ho := hb.canonicalOrder_cases
    rw [h.canonicalOrder_eq_one hE] at ho
    omega
  · exact ((h.primary_iff hE).mp hp hc).elim
  · exact ht

end IsPresentation

end ComplexGeometry.KodairaData
