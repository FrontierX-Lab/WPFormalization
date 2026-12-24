import Papers.WP.Proof.Local.SpherePlanarAllocation.CapLabels
import Papers.WP.Proof.Local.SourceRootFunctional.Literal

/-! Same actual planar WP factors and source multinomials after the
proved original-slot cap allocation equivalence. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical BigOperators
namespace WP.V5.Stage1.SphereAllocation
open WP.External WP.V5.Local WP.V5.ExteriorSource WP.V5.SourceSlotRealization
open WP.V5.RootFunctional WP.V5.GenuineChildCut WP.V5.Spectral
open WP.V5.Stage1.CutBoundary WP.Task2.CoefficientsWindows

theorem one_slot_volume {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (m d : ℕ) (hd : d=1) (L : Fin d→ℝ) (u : ℝ) (hL : ∀i,L i=u) :
    wpVolume G 0 (m+d) (carrierBoundaryLengths m L)=
      wpVolume G 0 (m+1) (carrierBoundaryLengths m (fun _ : Fin 1 => u)) := by
  subst d
  have h : L=(fun _ : Fin 1 => u) := funext hL
  rw [h]

theorem one_cap_cusp_first_vector (m : ℕ) (u : ℝ) :
    carrierBoundaryLengths m (fun _ : Fin 1 => u) ∘ Fin.revPerm=
      extendBoundaryLengths (m+1) (fun _ : Fin 1 => u) := by
  funext i
  refine Fin.cases ?_ (fun t => ?_) i
  · have he : Fin.revPerm (0 : Fin (m+1))=Fin.natAdd m (0 : Fin 1) := by
      ext
      simp only [Fin.revPerm_apply,Fin.val_rev,Fin.val_zero,Fin.val_natAdd]
      omega
    rw [Function.comp_apply,he]
    change Fin.append (fun _ : Fin m => (0:ℝ)) (fun _ : Fin 1 => u)
      (Fin.natAdd m 0)=_
    rw [Fin.append_right]
    change u=(if (0:ℕ)<1 then u else 0)
    exact (ite_eq_left zero_lt_one).symm
  · have he : Fin.revPerm t.succ=Fin.castAdd 1 t.rev := by
      ext
      simp only [Fin.revPerm_apply,Fin.val_rev,Fin.val_succ,Fin.val_castAdd]
      omega
    rw [Function.comp_apply,he]
    change Fin.append (fun _ : Fin m => (0:ℝ)) (fun _ : Fin 1 => u)
      (Fin.castAdd 1 t.rev)=_
    rw [Fin.append_left]
    change 0=(if t.val+1<1 then u else 0)
    exact (ite_eq_right (by omega)).symm

theorem actual_one_cap_volume {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (m : ℕ) (hm : 2 ≤ m) (u : ℝ) (hu : 0 ≤ u) :
    wpVolume G 0 (m+1) (carrierBoundaryLengths m (fun _ : Fin 1 => u))=
      wpVolume G 0 (m+1) (extendBoundaryLengths (m+1) (fun _ : Fin 1 => u)) := by
  have hs : WP.Stable 0 (m+1) := by change 2<2*0+(m+1);omega
  have hL : ∀i,0 ≤ carrierBoundaryLengths m (fun _ : Fin 1 => u) i := by
    intro i
    refine Fin.addCases (fun t => ?_) (fun t => ?_) i
    · change 0 ≤ Fin.append (fun _ : Fin m => (0:ℝ)) (fun _ : Fin 1 => u) (Fin.castAdd 1 t)
      rw [Fin.append_left]
    · change 0 ≤ Fin.append (fun _ : Fin m => (0:ℝ)) (fun _ : Fin 1 => u) (Fin.natAdd m t)
      rw [Fin.append_right]
      exact hu
  have h := actual_wp_volume_reindex P G 0 (m+1) (m+1)
    (carrierBoundaryLengths m (fun _ : Fin 1 => u)) Fin.revPerm hs hL
  rw [one_cap_cusp_first_vector] at h
  exact h.symm

variable {k n a : ℕ} (p : SlotPattern k) (E0 E : ExteriorAllocation p 0 n 0 a)
  {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)

theorem actual_slot_cap_volume (x : PositiveLengths (Fintype.card p.Edge)) (i : Fin k) :
    let b := slotBlockEquiv p E0 i
    wpVolume G (E.val.1 b) (E.val.2 b+b.val.card)
      (carrierBoundaryLengths (E.val.2 b)
        (fun t => p.slotLengths (fun e => x.val (edgeLab p e)) ((blockEnum p b t).val)))=
      wpVolume G 0 (E.val.2 b+1)
        (extendBoundaryLengths (E.val.2 b+1)
          (fun _ : Fin 1 => p.slotLengths (fun e => x.val (edgeLab p e)) i)) := by
  dsimp only
  let b := slotBlockEquiv p E0 i
  have hg := (spherical_euler_rigidity p E.val.1 E.val.2 E.property).2.2.2 b
  have hc := spherical_block_card_one p E0.val.1 E0.val.2 E0.property b
  have hslot (t : Fin b.val.card) : (blockEnum p b t).val=i := by
    have h := (blockEnum p b t).property
    have hb : b.val={i} := slotBlockEquiv_val p E0 i
    have hm : (blockEnum p b t).val∈({i}:Finset (Fin k)) :=
      Eq.mp (congrArg (fun s : Finset (Fin k) => (blockEnum p b t).val∈s) hb) h
    exact Finset.mem_singleton.mp hm
  have hp : 0 ≤ p.slotLengths (fun e => x.val (edgeLab p e)) i := by
    rw [source_slot_length p (fun _ => 0) (fun t : Fin 0 => Fin.elim0 t)]
    exact (x.property _).le
  rw [hg]
  exact (one_slot_volume G (E.val.2 b) b.val.card hc
    (fun t => p.slotLengths (fun e => x.val (edgeLab p e)) ((blockEnum p b t).val))
    (p.slotLengths (fun e => x.val (edgeLab p e)) i)
    (fun t => congrArg (p.slotLengths (fun e => x.val (edgeLab p e))) (hslot t))).trans
    (actual_one_cap_volume G (E.val.2 b)
      (spherical_cap_cusps p E.val.1 E.val.2 E.property b) _ hp)

/-- The ORIGINAL labelled multinomial and SAME actual one-boundary WP
volumes, now in original slot order. There is no extra cap permutation
factor and no cusp-label or boundary-length quotient is inserted. -/
theorem actual_spherical_exterior_weight (x : PositiveLengths (Fintype.card p.Edge)) :
    exteriorWeight (G:=G) p 0 0 a E x=
      (n.factorial:ℝ)/(a.factorial*
        (∏i : Fin k,((E.val.2 (slotBlockEquiv p E0 i)).factorial:ℝ)))*
      ∏i : Fin k,wpVolume G 0 (E.val.2 (slotBlockEquiv p E0 i)+1)
        (extendBoundaryLengths (E.val.2 (slotBlockEquiv p E0 i)+1)
          (fun _ : Fin 1 => p.slotLengths (fun e => x.val (edgeLab p e)) i)) := by
  dsimp only [exteriorWeight]
  rw [←(slotBlockEquiv p E0).prod_comp (fun b => ((E.val.2 b).factorial:ℝ)),
    ←(slotBlockEquiv p E0).prod_comp (fun b =>
      wpVolume G (E.val.1 b) (E.val.2 b+b.val.card)
        (carrierBoundaryLengths (E.val.2 b)
          (fun t => p.slotLengths (fun e => x.val (edgeLab p e)) ((blockEnum p b t).val))))]
  congr 1
  apply Finset.prod_congr rfl
  intro i _hi
  exact actual_slot_cap_volume p E0 E G x i

omit E in
include E0 in
/-- Complete finite sum on the SAME original exterior allocation domain,
with all labels and one actual cap factor per original physical slot. -/
theorem actual_exterior_sum_cap_vectors (hr : WP.Stable 0 (a+k))
    (x : PositiveLengths (Fintype.card p.Edge)) :
    let _ : Finite (ExteriorAllocation p 0 n 0 a) := finiteExteriorAllocation p 0 n 0 a hr
    let _ : Fintype (ExteriorAllocation p 0 n 0 a) := Fintype.ofFinite _
    let _ : Fintype (CapCuspVectors k n a) := Fintype.ofFinite _
    (∑E : ExteriorAllocation p 0 n 0 a,exteriorWeight (G:=G) p 0 0 a E x)=
      ∑m : CapCuspVectors k n a,
        (n.factorial:ℝ)/(a.factorial*(∏i : Fin k,((m.val i).factorial:ℝ)))*
        ∏i : Fin k,wpVolume G 0 (m.val i+1)
          (extendBoundaryLengths (m.val i+1)
            (fun _ : Fin 1 => p.slotLengths (fun e => x.val (edgeLab p e)) i)) := by
  let _ : Finite (ExteriorAllocation p 0 n 0 a) := finiteExteriorAllocation p 0 n 0 a hr
  let _ : Fintype (ExteriorAllocation p 0 n 0 a) := Fintype.ofFinite _
  let _ : Fintype (CapCuspVectors k n a) := Fintype.ofFinite _
  dsimp only
  let rhs (m : CapCuspVectors k n a) : ℝ :=
    (n.factorial:ℝ)/(a.factorial*(∏i : Fin k,((m.val i).factorial:ℝ)))*
      ∏i : Fin k,wpVolume G 0 (m.val i+1)
        (extendBoundaryLengths (m.val i+1)
          (fun _ : Fin 1 => p.slotLengths (fun e => x.val (edgeLab p e)) i))
  calc
    _=∑E : ExteriorAllocation p 0 n 0 a,rhs (capAllocationEquiv p E0 E) :=
      Finset.sum_congr rfl fun E _ => actual_spherical_exterior_weight p E0 E G x
    _=∑m : CapCuspVectors k n a,rhs m := (capAllocationEquiv p E0).sum_comp rhs

end WP.V5.Stage1.SphereAllocation
