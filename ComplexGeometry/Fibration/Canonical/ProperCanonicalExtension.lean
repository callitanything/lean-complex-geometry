module

public import ComplexGeometry.Fibration.DirectImage.RankOne.RankOneExtension
public import ComplexGeometry.Fibration.Section.FibreDimension
public import ComplexGeometry.Fibration.Canonical.FibreExtension

/-!
# Extension of signed canonical powers over a curve

For a proper holomorphic submersion with one independent section of a
fixed signed power on every fibre, each fibre section extends over a
tube. A common positive multiple of the canonical orders therefore
makes the exact order locally constant on a family with connected fibres.
-/

public section

open Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

variable {E F M B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : M → B}
variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ) ∞ B]
  (e : E ≃ₗ[ℂ] F × ℂ) (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (hpr : IsProperMap p)

include hpr

section

variable (m : ℤ) (hr : ∀ b, fibreSectionDimension e hp hd ((canonicalLine E M).power m) b = 1)

include hr

/-- A single section on the tube has nonzero image on every fibre there. -/
theorem exists_generating_canonicalPower_on_tube (b : B) :
    ∃ W : Opens B, b ∈ W ∧ ∃ s : canonicalPower E (fibreTube hp.continuous W) m,
      ∀ c : W, fibreRestrictionFromTube e hp hd c m s ≠ 0 := by
  obtain ⟨W, _, hb, v, hv⟩ := LineCocycle.exists_tube_section_of_finrank_one e hp hpr
    (V := ⊤) (L := (canonicalLine E M).power m)
    (fun _ x _ ↦ hd x) (fun c ↦ hr c.val) ⟨b, Opens.mem_top b⟩
  let s : canonicalPower E (fibreTube hp.continuous W) m :=
    ⟨v.val, (canonicalLine_sectionsOn E M m _) ▸ v.property⟩
  refine ⟨W, hb, s, ?_⟩
  intro c
  obtain ⟨x, hx, hn⟩ := hv c
  let y : ↥(p ⁻¹' {c.val}) := ⟨x.val, congrArg Subtype.val hx⟩
  have hs := (fibreRestrictionFromTube_ne_zero_iff e hp hd c m s y).mpr hn
  exact fun hz ↦ hs (congrFun (congrArg Subtype.val hz) y)

theorem exists_nonzero_fibreRestrictionFromTube (b : B) :
    ∃ (W : Opens B) (hb : b ∈ W) (s : canonicalPower E (fibreTube hp.continuous W) m),
      fibreRestrictionFromTube e hp hd ⟨b, hb⟩ m s ≠ 0 := by
  obtain ⟨W, hb, s, hs⟩ := exists_generating_canonicalPower_on_tube e hp hd hpr m hr b
  exact ⟨W, hb, s, hs ⟨b, hb⟩⟩

theorem exists_surjective_fibreRestrictionFromTube (b : B) :
    ∃ W : Opens B, b ∈ W ∧ ∀ c : W, Surjective (fibreRestrictionFromTube e hp hd c m) := by
  obtain ⟨W, hb, s, hs⟩ := exists_generating_canonicalPower_on_tube e hp hd hpr m hr b
  refine ⟨W, hb, ?_⟩
  intro c v
  have hdim := hr c.val
  rw [fibreSectionDimension_canonical] at hdim
  obtain ⟨z, hz⟩ := (finrank_eq_one_iff_of_ne_zero' _ (hs c)).mp hdim v
  exact ⟨z • s, by rw [map_smul, hz]⟩

end

variable (hc : ∀ b, IsConnected (p ⁻¹' {b})) {n : ℕ} (hn : 0 < n)
  (hm : ∀ b, fibreOrder e hp hd b ∣ n)

include hc hm hn

theorem exists_tube_frame_of_fibreOrder_dvd (b : B) :
    ∃ (U : Opens B) (s : canonicalPower E (fibreTube hp.continuous U) n),
      b ∈ U ∧ ∀ x, s.val x ≠ 0 := by
  have hpos (c) := Nat.pos_of_dvd_of_pos (hm c) hn
  apply (exists_tube_frame_iff_nonzero_restriction e hp hd hpr hc b n (hpos b)).mpr
  apply exists_nonzero_fibreRestrictionFromTube e hp hd hpr n
  intro c
  let : CompactSpace ↥(p ⁻¹' {c}) := isCompact_iff_compactSpace.mp
    (hpr.isCompact_preimage isCompact_singleton)
  let : ConnectedSpace ↥(p ⁻¹' {c}) := isConnected_iff_connectedSpace.mp (hc c)
  rw [fibreSectionDimension_canonical_of_order e hp hd c (hpos c) n,
    ite_eq_left (Int.natCast_dvd_natCast.mpr (hm c))]

variable [T2Space M] [SigmaCompactSpace M] [T2Space B]

theorem isLocallyConstant_fibreOrder_of_dvd :
    IsLocallyConstant (fibreOrder e hp hd) := by
  apply isLocallyConstant_fibreOrder e hp hd hpr hc
  intro b
  obtain ⟨U, s, hb, hs⟩ := exists_tube_frame_of_fibreOrder_dvd e hp hd hpr hc hn hm b
  exact ⟨U, n, s, hb, hn, hs⟩

theorem fibreOrder_eq_of_dvd [PreconnectedSpace B] (b c : B) :
    fibreOrder e hp hd b = fibreOrder e hp hd c :=
  (isLocallyConstant_fibreOrder_of_dvd e hp hd hpr hc hn hm).apply_eq_of_preconnectedSpace b c

end ComplexGeometry
