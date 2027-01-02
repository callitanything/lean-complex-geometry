module

import ComplexGeometry.Surface.Blowup.Transform.TransformMultipliers
import ComplexGeometry.Surface.Ruled.Rational.GeneratingTriple
import ComplexGeometry.Surface.Contraction.Canonical
public import ComplexGeometry.Manifold.Modification.FiniteCenterModification
public import ComplexGeometry.Surface.Intersection.Local.IntersectionAlgebra
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Surface.Blowup.Transform.PairedTransform
import ComplexGeometry.Surface.Blowup.Transform.TransformIntersection
import ComplexGeometry.Surface.Intersection.Cycle.ProperIntersection

/-!
# Resolving two sections with a common exceptional multiplicity
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module PointBlowup

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {ι κ : Type} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections}

/-- At each point blowup the mixed intersection and the target square
drop by the same positive square. At mixed intersection zero the three
sections generate a line of square one. -/
theorem exists_triple_on_modification (d : finrank ℂ E = 2)
    (hs : Dense {x | s.val x ≠ 0}) (ht : Dense {x | t.val x ≠ 0})
    (hf : (commonZeros s t).Finite)
    (u v : L.Hom K) (huv : ∀ x, u.val x ≠ 0 ∨ v.val x ≠ 0)
    (he : K.intersectionNumber d K = L.intersectionNumber d K + 1) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace E Z)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Z) (_ : CompactSpace Z) (_ : T2Space Z)
      (_ : ConnectedSpace Z) (π : Z → X), IsModificationOffFinite E π ∧
      ∃ (μ : Type) (H : LineCocycle E Z μ), H.intersectionNumber d H = 1 ∧
        ∃ b : Fin 3 → H.sections, ∀ x, (fun j ↦ (b j).val x) ≠ 0 := by
  let e : E ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod,d])
  obtain ⟨n,hn⟩ : ∃ n : ℕ, L.intersectionNumber d K < n :=
    ⟨(L.intersectionNumber d K).toNat + 1, by omega⟩
  induction n generalizing X ι κ with
  | zero =>
    have := intersectionNumber_nonneg d hs hf
    omega
  | succ n ih =>
    rcases Set.eq_empty_or_nonempty (commonZeros s t) with h | ⟨a,ha⟩
    · have hzero := (intersectionNumber_eq_zero_iff d hs hf).mpr h
      exact ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, id, IsModificationOffFinite.id E X, κ, K, by omega,
        exists_generating_triple u v huv h⟩
    obtain ⟨m,hm,s',t',hs',ht',hf'⟩ := exists_paired_transform e a hs ht hf ha
    have hpos : 0 < (m : ℤ) * m := mul_pos (by omega) (by omega)
    have h₁ := intersectionNumber_transformLine e a L K m m
    have h₂ := intersectionNumber_transformLine e a K K m m
    obtain ⟨Z,tZ,cZ,iZ,kZ,sZ,nZ,π,hπ,hH⟩ :=
      ih hs' ht' hf' (transformHom e a m u) (transformHom e a m v)
        (transformHom_generates e a m u v huv) (by omega) (by omega)
    exact ⟨Z,tZ,cZ,iZ,kZ,sZ,nZ,_,(PointBlowup.isModificationOffFinite e a).comp hπ,hH⟩

end ComplexGeometry.LineCocycle
