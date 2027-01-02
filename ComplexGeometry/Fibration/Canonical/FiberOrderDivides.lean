module

import ComplexGeometry.Fibration.DirectImage.TrivialRegularFiber
public import ComplexGeometry.Manifold.Canonical.Ring.Plurigenus
import ComplexGeometry.Fibration.Connected.CodiscreteFibers
import ComplexGeometry.LineBundle.Section.Identity
public import ComplexGeometry.Fibration.RegularFiber.Basic
import ComplexGeometry.LineBundle.Section.Compact
import ComplexGeometry.LineBundle.Tensor.Local
import ComplexGeometry.LineBundle.Picard.Order

/-!
# Divisibility forced by regular fibers

A section nonzero somewhere on a compact connected regular fiber
makes its restricted power trivial when the fiber has torsion
canonical bundle. A nonempty open family suffices to force divisibility
for every nonzero pluricanonical section on the total space.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E F : Type*} {M B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)

theorem regularFiberOrder_dvd_of_ne_zero {b : B}
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (hc : IsCompact (p ⁻¹' {b})) (hconn : IsConnected (p ⁻¹' {b}))
    (ht : 0 < (regularFiberAtlas e hp b hd).order)
    {m : ℤ} (s : ((canonicalLine E M).power m).sections)
    {x : M} (hx : p x = b) (hs : s.val x ≠ 0) :
    ((regularFiberAtlas e hp b hd).order : ℤ) ∣ m := by
  let C := regularFiberAtlas e hp b hd
  let : ChartedSpace F ↥(p ⁻¹' {b}) := C.chartedSpace
  let : IsManifold 𝓘(ℂ, F) ∞ ↥(p ⁻¹' {b}) := C.isManifold
  let : CompactSpace ↥(p ⁻¹' {b}) := isCompact_iff_compactSpace.mp hc
  let : ConnectedSpace ↥(p ⁻¹' {b}) := isConnected_iff_connectedSpace.mp hconn
  let T := ((canonicalLine E M).power m).pullback C.contMDiff_val
  have htor : T.IsTorsion := by
    refine ⟨C.order, ht, ?_⟩
    have htriv := (isTrivialOnRegularFiber_canonicalPower_iff e hp b hd
      (m * (C.order : ℤ))).mpr (dvd_mul_left (C.order : ℤ) m)
    change (((canonicalLine E M).power (m * (C.order : ℤ))).pullback C.contMDiff_val).IsTrivial at htriv
    change ((((canonicalLine E M).power m).pullback C.contMDiff_val).power (C.order : ℤ)).IsTrivial
    rw [← pullback_power, power_power]
    exact htriv
  let r : T.sections := ((canonicalLine E M).power m).pullbackSections C.contMDiff_val s
  let y : ↥(p ⁻¹' {b}) := ⟨x, by simpa using hx⟩
  have hr : r ≠ 0 := by
    intro hzero
    apply hs
    have hh := congrFun (congrArg Subtype.val hzero) y
    simpa [r, y] using hh
  have htriv : T.IsTrivial := ⟨r, htor.nowhere_zero hr⟩
  exact (isTrivialOnRegularFiber_canonicalPower_iff e hp b hd m).mp htriv

variable [PreconnectedSpace M] {d : ℕ}

theorem canonicalPower_eq_bot_of_fiberOrder {U : Set B} (hU : IsOpen U) (hne : U.Nonempty)
    (hd : ∀ b ∈ U, ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (hc : ∀ b ∈ U, IsCompact (p ⁻¹' {b})) (hconn : ∀ b ∈ U, IsConnected (p ⁻¹' {b}))
    (ht : ∀ b, ∀ hb : b ∈ U, 0 < (regularFiberAtlas e hp b (hd b hb)).order ∧
      d ∣ (regularFiberAtlas e hp b (hd b hb)).order)
    {m : ℤ} (hm : ¬ (d : ℤ) ∣ m) : canonicalPower E M m = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro f hf
  by_contra hf0
  let L := (canonicalLine E M).power m
  let s : L.sections := ⟨f, by simpa only [L, canonicalLine_sections] using hf⟩
  have hsn : s ≠ 0 := by
    intro hzero
    apply hf0
    exact congrArg Subtype.val hzero
  have hdense := L.dense_nonzero hsn
  obtain ⟨b, hb⟩ := hne
  obtain ⟨x, hx⟩ := (hconn b hb).nonempty
  have hpre : (p ⁻¹' U).Nonempty := by
    refine ⟨x, ?_⟩
    have hxb : p x = b := by simpa using hx
    simpa [hxb] using hb
  obtain ⟨y, hyU, hys⟩ := hdense.inter_open_nonempty (p ⁻¹' U) (hU.preimage hp.continuous) hpre
  have horder := regularFiberOrder_dvd_of_ne_zero e hp (hd (p y) hyU) (hc (p y) hyU)
    (hconn (p y) hyU) (ht (p y) hyU).1 s rfl hys
  have hdiv : (d : ℤ) ∣ ((regularFiberAtlas e hp (p y) (hd (p y) hyU)).order : ℤ) :=
    Nat.cast_dvd_cast (ht (p y) hyU).2
  exact hm (hdiv.trans horder)

theorem plurigenus_eq_zero_of_fiberOrder [T1Space B] [Nonempty B]
    (hpr : IsProperMap p) {S : Set B} (hS : S.Finite)
    (hd : ∀ b ∉ S, ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (hconn : ∀ b ∉ S, IsConnected (p ⁻¹' {b})) (hdpos : 0 < d)
    (ht : ∀ b, ∀ hb : b ∉ S, (regularFiberAtlas e hp b (hd b hb)).order = d)
    {m : ℕ} (hm : ¬ d ∣ m) : plurigenus E M m = 0 := by
  have hcod : Sᶜ ∈ Filter.codiscrete B := compl_mem_codiscrete_iff.mpr ⟨hS.isClosed, hS.isDiscrete⟩
  have hU : IsOpen Sᶜ := hS.isClosed.isOpen_compl
  have hne : (Sᶜ).Nonempty := (dense_of_mem_codiscrete_curve hcod).nonempty
  have hbot : canonicalPower E M (m : ℤ) = ⊥ := by
    apply canonicalPower_eq_bot_of_fiberOrder e hp hU hne hd
      (fun b hb ↦ hpr.isCompact_preimage isCompact_singleton) hconn
    · intro b hb
      rw [ht b hb]
      exact ⟨hdpos, dvd_refl d⟩
    · intro hdiv
      apply hm
      exact_mod_cast hdiv
  unfold plurigenus
  rw [hbot]
  exact Module.finrank_zero_of_subsingleton

end ComplexGeometry.LineCocycle
