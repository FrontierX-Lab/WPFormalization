import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinMixedOrbit

/-! Each conditional weight lies in the unit interval, including all mixed intermediate cuts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Filter MeasureTheory Set
open scoped _root_.Topology

variable {g n : ℕ}
local notation "V" => WP.boundaryVolumeModel topologicalPsiTheory
open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN
open scoped ENNReal

namespace Sweep

theorem next_le (hg : 3 ≤ g) (q : List (Fin n × ℝ))
    (hb : ∀ z ∈ q, z.2 ≤ ShortExit.bound) (i : Fin n)
    (hd : (i :: q.map Prod.fst).Nodup) (L : Fin n → ℝ) (hL : ∀ j, 0 ≤ L j)
    (hz : ∀ j ∈ q.map Prod.fst, L j = 0) (x : ℝ) (hx : 0 ≤ x) :
    tree hg q _ (update_nonneg hL i hx) ≤ child g (rest L i q.length) x := by
  induction q generalizing i L x with
  | nil =>
    rw [tree,List.length_nil,terminal hg i hL hx]
  | cons a q ih =>
    obtain ⟨j,r⟩ := a
    rw [List.map_cons] at hd hz
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hd
    have hj : j ≠ i := by rintro rfl; exact hi (.head _)
    have hr : r ≤ ShortExit.bound := hb _ (.head _)
    rw [List.length_cons,next_source hg i hL hx q.length hj (hz _ (.head _)),tree]
    have hf (S : Fixed) : S.ν univ ≠ ⊤ := by
      rw [S.measure_volume]
      exact actualWPModuliMeasure_finite _ _ _ S.hs S.hp
    apply ENNReal.toReal_mono (hf _)
    apply orbital_le _ _ _ hr
    intro y hy
    simp only [dite_eq_left hy.1.le]
    apply ENNReal.ofReal_le_one.mpr
    apply (div_le_one (child_mass hg _ (rest_nonneg (update_nonneg hL i hx) j q.length)
      hy.1.le).1).mpr
    apply ih (fun z h => hb z (.tail _ h)) j ht _ (update_nonneg hL i hx) _ y hy.1.le
    intro k hk
    have he : k ≠ i := by rintro rfl; exact hi (.tail _ hk)
    rw [Function.update_of_ne he]
    exact hz _ (.tail _ hk)

theorem weight_le (hg : 3 ≤ g) (i : Fin n) (q : List (Fin n × ℝ))
    (hd : (i :: q.map Prod.fst).Nodup) (hb : ∀ z ∈ q, z.2 ≤ ShortExit.bound)
    {x : ℝ} (hx : 0 ≤ x) : weight hg i q x ≤ 1 := by
  rw [weight,nextMass,dite_eq_left hx]
  have ht := rest_nonneg (L := 0) (fun _ => le_rfl) i q.length
  apply ENNReal.ofReal_le_one.mpr
  apply (div_le_one (child_mass hg _ ht hx).1).mpr
  exact next_le hg q hb i hd 0 (fun _ => le_rfl) (fun _ _ => rfl) x hx

end Sweep

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
