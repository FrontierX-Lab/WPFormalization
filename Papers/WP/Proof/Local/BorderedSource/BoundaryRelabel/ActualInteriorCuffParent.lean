import Papers.WP.Proof.Local.CutNielsen.Scope
import Papers.WP.Proof.Local.FullWordCut.AxisSets

/-! A primitive simple physical axis wholly inside an actual cut chamber
remains primitive and simple on the very same cofinite ambient quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutNielsen WP.V5.Local.CutTree WP.V5.Local.CosetUnfolding
open WP.V5.Local.BasedCarrier
open WP.V5.Local.FullWordCut (axisSet_conjugate)

variable (R : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis R)
  (v : Vertex R cut)
local notation "S" => componentSurface R cut v
local notation "K" => componentStabilizer R cut v

private theorem original_deck_same_chamber (d : Deck R) {z : ℍ}
    (h₀ : z ∈ componentRegion R cut v) (h₁ : (d : PSL2) • z ∈ componentRegion R cut v) :
    d ∈ K := by
  have hD : (d : PSL2) • z ∈ componentRegion R cut (componentAction R cut d v) := by
    rw [componentRegion_move]
    exact mem_image_of_mem _ h₀
  apply (mem_componentStabilizer_iff R cut v d).2
  exact hD.2.symm.trans h₁.2

/-- Interior placement in one native chamber gives the same primitive
and simple full period downstairs in the original parent. -/
theorem actual_simple_chamber_axis_embeds_in_parent
    (a : PSLAxis S) (ha : InjOn (projection S ∘ a.axis) (Ico 0 a.period))
    (hInside : range a.axis ⊆ componentRegion R cut v) :
    ∃ b : PSLAxis R, b.axis = a.axis ∧ b.period = a.period ∧
      (b.deck : PSL2) = (a.deck : PSL2) ∧
      InjOn (projection R ∘ b.axis) (Ico 0 b.period) := by
  let j : Deck S →* Deck R := Subgroup.inclusion (subgroupPSL_le R K)
  have hFixedRoot (d : Deck R) (k : ℕ) (hd : d^k = j a.deck) : d ∈ K := by
    have hAx : IsAxial (a.deck : PSL2) := ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
    have hComm : (d : PSL2) * (a.deck : PSL2) * (d : PSL2)⁻¹ = (a.deck : PSL2) := by
      have h := congrArg Subtype.val hd
      change (d : PSL2)^k = (a.deck : PSL2) at h
      rw [←h,(Commute.refl (d : PSL2)).pow_right k |>.eq,mul_assoc,mul_inv_cancel,mul_one]
    have hImage : (fun p : ℍ => (d : PSL2) • p) '' range a.axis = range a.axis := by
      rw [←axisSet_eq_range _ _ a.isometry _ a.period_pos a.translates,←axisSet_conjugate,hComm]
    apply original_deck_same_chamber R cut v d (hInside (mem_range_self 0))
    exact hInside (hImage ▸ mem_image_of_mem _ (mem_range_self 0))
  let b : PSLAxis R :=
    { axis := a.axis
      isometry := a.isometry
      period := a.period
      period_pos := a.period_pos
      deck := j a.deck
      translates := a.translates
      primitive := fun d k hk hd => by
        let d' : Deck S := ⟨d.val,Subgroup.mem_map.mpr ⟨d,hFixedRoot d k hd,rfl⟩⟩
        have he : d'^k = a.deck := by
          apply Subtype.ext
          exact congrArg (fun x : Deck R => x.val) hd
        exact a.primitive d' k hk he }
  refine ⟨b,rfl,rfl,rfl,?_⟩
  intro s hs t ht he
  obtain ⟨d,hd⟩ := (projection_eq_iff R (a.axis s) (a.axis t)).mp he
  have hi : d ∈ K := original_deck_same_chamber R cut v d
    (hInside (mem_range_self s)) (hd.symm ▸ hInside (mem_range_self t))
  let d' : Deck S := ⟨d.val,Subgroup.mem_map.mpr ⟨d,hi,rfl⟩⟩
  apply ha hs ht
  exact (projection_eq_iff S (a.axis s) (a.axis t)).mpr ⟨d',hd⟩

#print axioms actual_simple_chamber_axis_embeds_in_parent

end WP.V5.BoundaryRelabelProposal
