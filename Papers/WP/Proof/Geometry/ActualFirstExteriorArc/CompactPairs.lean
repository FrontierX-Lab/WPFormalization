import Papers.WP.Proof.Geometry.ActualFirstExteriorArc.Separation
import Papers.WP.Proof.Geometry.ActualExteriorArc.Localization
import Mathlib.Topology.Order.Compact

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FirstExteriorArc
open Set Metric WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open CutNeighborhood
variable (Δ : Subgroup SL(2,ℝ)) (F : Finset (Classes.Primitive Δ))

/-- Exact finite-radius endpoint pairs in DISTINCT selected actual lift chambers. -/
def localizedPairs {k : ℕ} (z : Fin k → ℍ) (K : Set ℍ) (B : ℝ) : Set (ℍ×ℍ) :=
  {p | p.1∈K ∧ p.2∈cthickening B K ∧
    ∃ C D : selectedComponents Δ F z,
      C≠D ∧ p.1∈componentClosure Δ F C.val ∧ p.2∈componentClosure Δ F D.val}

/-- The actual index pairs whose closures meet the two fixed compact loci. -/
def localizedIndexPairs {k : ℕ} (z : Fin k → ℍ) (K : Set ℍ) (B : ℝ) :
    Set (selectedComponents Δ F z × selectedComponents Δ F z) :=
  {CD | CD.1≠CD.2 ∧ (componentClosure Δ F CD.1.val ∩ K).Nonempty ∧
    (componentClosure Δ F CD.2.val ∩ cthickening B K).Nonempty}

variable [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hs : ∀ c∈F,InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c∈F,∀ d∈F,c≠d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

include hs hd

lemma localizedIndexPairs_finite {k : ℕ} (z : Fin k → ℍ)
    (K : Set ℍ) (hK : IsCompact K) (B : ℝ) :
    (localizedIndexPairs Δ F z K B).Finite := by
  have hl := finite_selected_closures_meeting_compact Δ F z hs hd K hK
  have hr := finite_selected_closures_meeting_compact Δ F z hs hd (cthickening B K) hK.cthickening
  exact (hl.prod hr).subset (fun _ h => ⟨h.2.1,h.2.2⟩)

lemma localizedPairs_compact {k : ℕ} (z : Fin k → ℍ)
    (K : Set ℍ) (hK : IsCompact K) (B : ℝ) :
    IsCompact (localizedPairs Δ F z K B) := by
  have he : localizedPairs Δ F z K B = (K ×ˢ cthickening B K) ∩
      ⋃ CD∈localizedIndexPairs Δ F z K B,
        componentClosure Δ F CD.1.val ×ˢ componentClosure Δ F CD.2.val := by
    apply Set.Subset.antisymm
    · intro p hp
      obtain ⟨hx,hy,C,D,hne,hC,hD⟩ := hp
      refine ⟨⟨hx,hy⟩,mem_iUnion.mpr ⟨(C,D),mem_iUnion.mpr ?_⟩⟩
      exact ⟨⟨hne,⟨p.1,hC,hx⟩,⟨p.2,hD,hy⟩⟩,hC,hD⟩
    · intro p hp
      obtain ⟨CD,hCD⟩ := mem_iUnion.mp hp.2
      obtain ⟨hidx,hpoint⟩ := mem_iUnion.mp hCD
      exact ⟨hp.1.1,hp.1.2,CD.1,CD.2,hidx.1,hpoint.1,hpoint.2⟩
  rw [he]
  apply (hK.prod hK.cthickening).inter_right
  apply (localizedIndexPairs_finite Δ F hs hd z K hK B).isClosed_biUnion
  intro CD _hCD
  exact (componentClosure_closed Δ F CD.1.val).prod (componentClosure_closed Δ F CD.2.val)

/-- A positive minimum is actually attained over the finite localized
actual chamber pairs, with the original SAME-cut maps as normal inputs. -/
theorem localizedPairs_minimum {k : ℕ} (z : Fin k → ℍ)
    (hinj : ∀ i,InjOn (ambientMap Δ F (z i)) (coreImage Δ F (z i)))
    (hpair : Pairwise (fun i j => Disjoint
      (ambientMap Δ F (z i) '' coreImage Δ F (z i))
      (ambientMap Δ F (z j) '' coreImage Δ F (z j))))
    (K : Set ℍ) (hK : IsCompact K) (B : ℝ)
    (hne : (localizedPairs Δ F z K B).Nonempty) :
    ∃ p∈localizedPairs Δ F z K B, 0<dist p.1 p.2 ∧
      ∀ q∈localizedPairs Δ F z K B,dist p.1 p.2≤dist q.1 q.2 := by
  obtain ⟨p,hp,hmin⟩ := (localizedPairs_compact Δ F hs hd z K hK B).exists_isMinOn hne
    (continuous_fst.dist continuous_snd).continuousOn
  refine ⟨p,hp,dist_pos.mpr ?_,hmin⟩
  obtain ⟨_,_,C,D,hCD,hC,hD⟩ := hp
  intro he
  exact Set.disjoint_left.mp
    (selected_component_closures_pairwise_disjoint Δ F z hinj hpair hCD) hC (he.symm ▸ hD)

end WP.V5.Stage1.FirstExteriorArc
