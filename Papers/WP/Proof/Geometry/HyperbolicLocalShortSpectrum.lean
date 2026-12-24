import Papers.WP.Proof.Geometry.HyperbolicBoundedClassRepresentative

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.FreeLoops

open Axial Axial.Classification PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- There are only finitely many actual primitive closed geodesic classes
of bounded length whose actual traces meet a specified quotient metric ball.
No global compactness or finite-area assumption is used. -/
theorem finite_short_classes_meeting_ball (z : ℍ) (L R : ℝ) :
    Set.Finite {c : Classes.Primitive Γ | Classes.length Γ c ≤ L ∧
      (Classes.trace Γ c ∩ closedBall (OrbitSurface.projection Γ z) R).Nonempty} := by
  classical
  let S := {c : Classes.Primitive Γ | Classes.length Γ c ≤ L ∧
    (Classes.trace Γ c ∩ closedBall (OrbitSurface.projection Γ z) R).Nonempty}
  let D := {γ : Γ | dist z ((γ : SL(2, ℝ)) • z) ≤ L + 2 * R}
  have hD : D.Finite := finite_bounded_deck_displacement Γ z (L + 2 * R)
  have hrep (c : S) : ∃ γ : Γ, γ ∈ D ∧
      ∃ hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|,
      ∃ hpγ : ∀ a : Γ, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ γ,
        Classes.classOf Γ (primitiveAxis Γ γ hγ hpγ) = c.val :=
    exists_bounded_deck_of_class_meets_ball Γ z L R c.val c.property.1 c.property.2
  choose γ hmem hhyper hprimitive hclass using hrep
  let F : S → D := fun c => ⟨γ c, hmem c⟩
  have hF : Function.Injective F := by
    intro c d he
    have heγ : γ c = γ d := congrArg Subtype.val he
    apply Subtype.ext
    calc
      c.val = Classes.classOf Γ (primitiveAxis Γ (γ c) (hhyper c) (hprimitive c)) := (hclass c).symm
      _ = Classes.classOf Γ (primitiveAxis Γ (γ d) (hhyper d) (hprimitive d)) := by
        congr 2
      _ = d.val := hclass d
  have : Finite D := hD.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_injective F hF)

/-- Boundedness of the specified part of the actual surface suffices for
local finiteness of its bounded-length primitive geodesic spectrum. -/
theorem finite_short_classes_meeting_bounded (K : Set (OrbitSurface Γ))
    (hK : Bornology.IsBounded K) (L : ℝ) :
    Set.Finite {c : Classes.Primitive Γ | Classes.length Γ c ≤ L ∧
      (Classes.trace Γ c ∩ K).Nonempty} := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall (OrbitSurface.projection Γ UpperHalfPlane.I)
  apply (finite_short_classes_meeting_ball Γ UpperHalfPlane.I L R).subset
  intro c hc
  exact ⟨hc.1, hc.2.mono (fun x hx => ⟨hx.1, hR hx.2⟩)⟩

/-- The compact-set version needed for a subsequent actual compact-core
argument on noncompact finite-area surfaces. -/
theorem finite_short_classes_meeting_compact (K : Set (OrbitSurface Γ))
    (hK : IsCompact K) (L : ℝ) :
    Set.Finite {c : Classes.Primitive Γ | Classes.length Γ c ≤ L ∧
      (Classes.trace Γ c ∩ K).Nonempty} :=
  finite_short_classes_meeting_bounded Γ K hK.isBounded L

/-- As a genuine special case, a compact actual quotient surface has finite
entire bounded-length primitive spectrum. Compactness is explicit here and
is not silently imposed on the original cusped-surface target. -/
theorem finite_short_classes_of_compact_surface [CompactSpace (OrbitSurface Γ)] (L : ℝ) :
    Set.Finite {c : Classes.Primitive Γ | Classes.length Γ c ≤ L} := by
  apply (finite_short_classes_meeting_compact Γ univ isCompact_univ L).subset
  intro c hc
  refine ⟨hc, ?_⟩
  exact ⟨OrbitSurface.projection Γ ((Classes.representative Γ c).axis 0),
    ⟨_, ⟨0, rfl⟩, rfl⟩, mem_univ _⟩

/-- The actual finite list of short primitive classes meeting the specified
compact set, retaining that geometric membership condition explicitly. -/
def localShortClasses (K : Set (OrbitSurface Γ)) (hK : IsCompact K) (L : ℝ) :
    Finset (Classes.Primitive Γ) := (finite_short_classes_meeting_compact Γ K hK L).toFinset

theorem mem_localShortClasses (K : Set (OrbitSurface Γ)) (hK : IsCompact K)
    (L : ℝ) (c : Classes.Primitive Γ) : c ∈ localShortClasses Γ K hK L ↔
      Classes.length Γ c ≤ L ∧ (Classes.trace Γ c ∩ K).Nonempty :=
  Set.Finite.mem_toFinset _

/-- Actual whole short spectrum in the explicitly compact-surface special
case. This does not substitute compactness for the cusped target. -/
def shortClassesOfCompactSurface [CompactSpace (OrbitSurface Γ)] (L : ℝ) :
    Finset (Classes.Primitive Γ) := (finite_short_classes_of_compact_surface Γ L).toFinset

theorem mem_shortClassesOfCompactSurface [CompactSpace (OrbitSurface Γ)]
    (L : ℝ) (c : Classes.Primitive Γ) : c ∈ shortClassesOfCompactSurface Γ L ↔
      Classes.length Γ c ≤ L := Set.Finite.mem_toFinset _

end WP.Geometry.HyperbolicModel.FreeLoops
