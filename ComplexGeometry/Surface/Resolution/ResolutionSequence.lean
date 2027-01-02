module

public import ComplexGeometry.Surface.Adjunction.SequenceAdjunction
public import ComplexGeometry.Surface.Resolution.ResolutionOn
import ComplexGeometry.Surface.Resolution.Equation.ContactDrop

/-!
# A resolution as a sequence of strict transforms with a specified unchanged locus
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open PointBlowup
universe u

namespace LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  {ι : Type u} {L : LineCocycle E X ι} {s : L.sections} {K : Set X}
  (e : E ≃L[ℂ] ℂ × ℂ)

/-- Extract a sequence whose composite is an isomorphism away from
the original nonsmooth points in the prescribed set. -/
theorem HasSmoothStrictTransformOn.exists_sequence (h : HasSmoothStrictTransformOn e s K) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : T2Space Y)
      (κ : Type u) (A : LineCocycle E Y κ) (t : A.sections) (m : List ℕ) (p : Y → X),
      IsStrictTransformSequence s t m p ∧ (∀ k ∈ m, 2 ≤ k) ∧
      (∀ y, p y ∈ K → HasSmoothSupportAt t y) ∧
      ∀ y, p y ∉ {x ∈ K | ¬ HasSmoothSupportAt s x} →
        IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p y ∧
        (∀ z, p z = p y → z = y) ∧ (t.val y = 0 ↔ s.val (p y) = 0) := by
  induction h with
  | @smooth X _ _ _ _ ι L s K hs =>
    refine ⟨X,_,_,_,_,ι,L,s,[],id,.refl _,by simp,hs,fun y _ ↦ ⟨?_,fun _ h ↦ h,Iff.rfl⟩⟩
    exact (Diffeomorph.refl 𝓘(ℂ,E) X ∞).isLocalDiffeomorph y
  | @step X _ _ _ _ ι L s K a ha hn hs hm tail ih =>
    obtain ⟨Y,_,_,_,_,κ,A,t,m,p,hp,hk,ht,hu⟩ := ih
    refine ⟨Y,_,_,_,_,κ,A,t,_,_,.cons e a hs hp,?_,ht,?_⟩
    · simpa only [List.forall_mem_cons] using And.intro hm hk
    intro y hy
    change blowdown e a (p y) ∉ {x ∈ K | ¬ HasSmoothSupportAt s x} at hy
    have hne : blowdown e a (p y) ≠ a := by
      intro he
      exact hy (he.symm ▸ (show a ∈ {x ∈ K | ¬ HasSmoothSupportAt s x} from ⟨ha,hn⟩))
    have ho := hu y (fun h' ↦ hy ⟨h'.1,fun hw ↦
      h'.2 (smoothSupportAt_strictTransform_of_ne e a s hs hne hw)⟩)
    have hi := isLocalDiffeomorphAt_blowdown e a hne
    refine ⟨ho.1.comp _ _ hi,?_,ho.2.2.trans (strictTransform_eq_zero_iff e a s hs hne)⟩
    intro z hz
    apply ho.2.1
    change blowdown e a (p z) = blowdown e a (p y) at hz
    exact (PointReplacement.lift_base (fun h' ↦ hne (hz.symm.trans h') : (p z).base ≠ a)).symm.trans
      ((congrArg (lift e a) hz).trans (PointReplacement.lift_base hne))

theorem HasSmoothStrictTransformOn.of_univ
    (h : HasSmoothStrictTransformOn e s univ) :
    HasSmoothStrictTransform s := by
  obtain ⟨Y,_,_,_,_,κ,A,t,m,p,hs,hk,ht,_⟩ := h.exists_sequence e
  exact ⟨Y,_,_,_,_,κ,A,t,m,p,hs,hk,
    (isSmoothHypersurface_iff_hasSmoothSupportAt t).mpr fun y ↦ ht y (mem_univ _)⟩

end LineCocycle

end ComplexGeometry
