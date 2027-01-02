module

import ComplexGeometry.Fibration.Sphere.Rank.FirstValueExt
import ComplexGeometry.Fibration.Sphere.Rational.ParallelEdge
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic
public import ComplexGeometry.Topology.FiberBundle.Parallel.ParallelFiberClasses
import ComplexGeometry.Topology.FiberBundle.Parallel.ParallelRestriction

/-!
# Unique realization of parallel classes, including the unpunctured sphere
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {S : Set RiemannSphere} (hs : S.Finite)
  (hd : ∀ x, p x ∉ S → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (e : E ≃ₗ[ℂ] F × ℂ)
  (hsurj : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))
  (hb₁ : firstBettiNumber X = 0) (hb₂ : bettiNumber X 2 = 0)

include hsurj hc hb₁ hb₂

/-- Choose auxiliary punctures separately and compare the sections on
their common domain. The given exceptional set may be empty. -/
theorem existsUnique_section_parallelFiberClasses_sphere
    (c : parallelFiberClasses (⟨p, hp.continuous⟩ : C(X, RiemannSphere))
      ⟨Sᶜ, hs.isClosed.isOpen_compl⟩ 1) :
    ∃! s : moduleCohomology (holomorphicFirstDirectImage hp) 0,
      ∀ (b : RiemannSphere) (hb : b ∉ S),
        let A := regularFiberAtlas e hp b (fun x hx ↦ hd x (hx.symm ▸ hb))
        letI := A.chartedSpace
        letI : CompactSpace ↥(p ⁻¹' {b}) :=
          isCompact_iff_compactSpace.mp (hp.continuous.isProperMap.isCompact_preimage isCompact_singleton)
        holomorphicFirstValue hp A.contMDiff_val (b := b) (fun z ↦ z.property) s =
          rationalToHolomorphic F ↥(p ⁻¹' {b}) 1 (c.val ⟨b, hb⟩) := by
  classical
  have not_mem_insert {a b : RiemannSphere} {T : Set RiemannSphere} :
      b ∉ insert a T ↔ b ≠ a ∧ b ∉ T := by simp
  let p₀ : C(X, RiemannSphere) := ⟨p, hp.continuous⟩
  let U : Opens RiemannSphere := ⟨Sᶜ, hs.isClosed.isOpen_compl⟩
  let W (a : RiemannSphere) : Opens RiemannSphere :=
    ⟨(insert a S)ᶜ, (hs.insert a).isClosed.isOpen_compl⟩
  have hle (a : RiemannSphere) : W a ≤ U := by
    intro b hb
    exact (not_mem_insert.mp hb).2
  have hdr (a : RiemannSphere) (x : X) (hx : p x ∉ insert a S) :
      Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) := hd x (not_mem_insert.mp hx).2
  let ca (a : RiemannSphere) := restrictParallel p₀ (hle a) 1 c
  choose s hval using fun a : RiemannSphere ↦
    exists_section_parallelFiberClasses_sphere hp (hs.insert a) ⟨a, mem_insert a S⟩
      (hdr a) hsurj hb₁ hb₂ e (ca a)
  have hall (a d : RiemannSphere) : s a = s d := by
    apply holomorphicFirstValue_ext_sphere hp ((hs.insert a).insert d)
      (fun x hx ↦ hd x (not_mem_insert.mp (not_mem_insert.mp hx).2).2) e hsurj hc
    intro b hb
    have hba : b ∉ insert a S := (not_mem_insert.mp hb).2
    have hbd : b ∉ insert d S := by
      have hh := not_mem_insert.mp hb
      exact not_mem_insert.mpr ⟨hh.1, (not_mem_insert.mp hh.2).2⟩
    let A := regularFiberAtlas e hp b (fun x hx ↦ hd x (hx.symm ▸ (not_mem_insert.mp hba).2))
    let : ChartedSpace F ↥(p ⁻¹' {b}) := A.chartedSpace
    exact (hval a b hba).trans (hval d b hbd).symm
  let a₀ : RiemannSphere := Classical.choice inferInstance
  refine ⟨s a₀, ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha⟩ := exists_ne b
    have hba : b ∉ insert a S := not_mem_insert.mpr ⟨Ne.symm ha, hb⟩
    rw [hall a₀ a]
    exact hval a b hba
  · intro t ht
    apply holomorphicFirstValue_ext_sphere hp hs hd e hsurj hc
    intro b hb
    exact (ht b hb).trans (by
      obtain ⟨a, ha⟩ := exists_ne b
      have hba : b ∉ insert a S := not_mem_insert.mpr ⟨Ne.symm ha, hb⟩
      rw [hall a₀ a]
      exact (hval a b hba).symm)

end ComplexGeometry
