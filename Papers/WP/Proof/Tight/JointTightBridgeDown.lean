import Papers.WP.Proof.Tight.JointTightShortArc
import Papers.WP.Proof.Local.Complement.AxisContainment
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualChamberFrontierWall
import Papers.WP.Proof.Local.CutNielsen.CoreContainment
import Papers.WP.Proof.Local.BorderedSource.ReferenceRootCuff
import Papers.WP.Proof.Geometry.ActualFiniteCutInteriorPrimitives

/-! Descend a simple primitive chamber axis to the original cut surface. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightBridgeDown
open Set Function
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreCover WP.V5.Local.BorderedSource
open WP.V5.Local.ParabolicCut WP.V5.Stage1.FirstExteriorArc
open WP.V5.BoundaryRelabelProposal WP.Geometry.HyperbolicModel.FiniteCut
open WP.V5.Local.FullWordCut (axisSet_conjugate)
open WP.V5.Local.Complement

variable {Γ : SurfaceGroup} {m : ℕ} (A : Fin m → PSLAxis Γ) (hs : IsSimpleCut Γ A)
    (c : Vertex Γ A) (d : Deck Γ) (hd : d • c = c) (hax : IsAxial (d : PSL2))

def Located : Prop :=
  axisSet (d : PSL2) ⊆ componentRegion Γ A c ∨
  ∃ L : LiftedWall Γ A, axisSet (d : PSL2) ⊆ L.val ∧ L.val ⊆ frontier (componentRegion Γ A c)

include hs hd hax in
theorem locate : Located A c d := by
  have hc := stabilizer_axis_in_closure Γ A hs c d
    ((mem_componentStabilizer_iff _ _ _ _).mpr hd) hax
  obtain ⟨a,ha,p,hp,ht⟩ := hax
  have hx := axisSet_eq_range _ a ha p hp ht
  rw [hx] at hc
  obtain ⟨hconv,he⟩ := WP.V5.Local.Complement.Classical.cut_component_geometry Γ A hs c
  unfold Located
  rw [hx]
  rcases isometric_axis_interior_or_frontier _ isClosed_closure hconv a ha hc with hi|hf
  · exact Or.inl (he ▸ hi)
  obtain ⟨L,hL⟩ := original_frontier_geodesic_contained_in_one_lifted_wall Γ A hs c
    a ha.continuous hf
  refine Or.inr ⟨L,hL,?_⟩
  obtain ⟨u,v,_,_,_,hu,hv,hg⟩ := wall_two_chambers Γ A hs L
  obtain ⟨U,hU,hxU,hSub⟩ := hg _ (hL (mem_range_self 0))
  obtain ⟨y,hy,hyC⟩ := mem_closure_iff_nhds.mp (hc (mem_range_self 0)) U (hU.mem_nhds hxU)
  rcases hSub hy with (hyL|hyA)|hyB
  · exact False.elim (((mem_cutOpen_iff_wallValue Γ A y).mp hyC.1 L)
      ((wallValue_eq_zero_iff Γ A L y).mpr hyL))
  · exact hyA.2.symm.trans hyC.2 ▸ hu
  exact hyB.2.symm.trans hyC.2 ▸ hv

include hs in
theorem wall_of_meeting (L : LiftedWall Γ A) (e : Deck Γ) (z : ℍ)
    (hz : z ∈ L.val) (hw : (e : PSL2) • z ∈ L.val) :
    e ∈ wallStabilizer Γ A L := by
  apply (mem_wallStabilizer_iff_move Γ A L e).mpr
  by_contra h
  exact Set.disjoint_left.mp (native_lifted_walls_disjoint Γ A hs h) ⟨z,hz,rfl⟩ hw

include hs in
theorem fixed_of_meeting (h : Located A c d) (e : Deck Γ) (z : ℍ)
    (hz : z ∈ axisSet (d : PSL2)) (hw : (e : PSL2) • z ∈ axisSet (d : PSL2)) :
    e • c = c := by
  rcases h with h|⟨L,h,hL⟩
  · have hm : (e : PSL2) • z ∈ componentRegion Γ A (componentAction Γ A e c) := by
      rw [componentRegion_move]
      exact ⟨z,h hz,rfl⟩
    exact hm.2.symm.trans (h hw).2
  exact wallStabilizer_fixes_chamber Γ A hs L e (wall_of_meeting A hs L _ _ (h hz) (h hw)) c hL

include hs hax in
theorem root_fixed (h : Located A c d) (e : Deck Γ) (n : ℕ) (he : e ^ n = d) :
    e • c = c := by
  have hc : (e : PSL2) * (d : PSL2) * (e : PSL2)⁻¹ = (d : PSL2) := by
    rw [← he,Subgroup.coe_pow]
    group
  have hv := axisSet_conjugate (d : PSL2) (e : PSL2)
  rw [hc] at hv
  obtain ⟨a,ha,p,hp,ht⟩ := hax
  have hz : a 0 ∈ axisSet (d : PSL2) := by
    rw [axisSet_eq_range _ a ha p hp ht]
    exact mem_range_self _
  exact fixed_of_meeting A hs c d h e _ hz (hv.symm ▸ mem_image_of_mem _ hz)

theorem signed_power (a : PSLAxis Γ) (b : Deck Γ) (n : ℤ) (h : b ^ n = a.deck) :
    a.deck = b ∨ a.deck = b⁻¹ := by
  have hh (x : Deck Γ) (j : ℕ) (hj : x ^ j = a.deck) : a.deck = x := by
    match j with
    | 0 =>
      exact (a.primitive 1 2 le_rfl (by simpa using hj)).elim
    | 1 => simpa using hj.symm
    | j + 2 => exact (a.primitive x _ (by omega) hj).elim
  obtain ⟨k,rfl|rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast] at h
    exact Or.inl (hh _ _ h)
  rw [zpow_neg,zpow_natCast,← inv_pow] at h
  exact Or.inr (hh _ _ h)

include hs in
theorem meeting_cut (a : PSLAxis Γ) (hd : a.deck = d) (h : Located A c d) (i : Fin m) :
    Disjoint (pslAxisTrace Γ a) (pslAxisTrace Γ (A i)) ∨
      pslConjugateOrInverse a.deck (A i).deck := by
  by_cases hdi : Disjoint (pslAxisTrace Γ a) (pslAxisTrace Γ (A i))
  · exact Or.inl hdi
  rw [Set.not_disjoint_iff] at hdi
  obtain ⟨_,⟨_,⟨t,rfl⟩,rfl⟩,⟨_,⟨s,rfl⟩,he⟩⟩ := hdi
  have hh : axisSet (d : PSL2) = range a.axis := by
    rw [← hd,axisSet_eq_range _ a.axis a.isometry _ a.period_pos a.translates]
  rcases h with h|⟨L,h,_⟩
  · apply False.elim
    rw [hh] at h
    apply (h (mem_range_self t)).1
    exact mem_iUnion.mpr ⟨i,_,mem_range_self s,he⟩
  rw [hh] at h
  obtain ⟨g,hg⟩ := (projection_eq_iff Γ _ _).mp he
  let K : LiftedWall Γ A :=
    ⟨(fun z : ℍ => (g : PSL2) • z) '' range (A i).axis,i,g,rfl⟩
  have hLK : L = K := by
    by_contra hn
    exact Set.disjoint_left.mp (native_lifted_walls_disjoint Γ A hs hn)
      (h (mem_range_self t)) ⟨_,mem_range_self s,hg⟩
  have hK : range a.axis ⊆ K.val := hLK ▸ h
  have hk : a.deck ∈ wallStabilizer Γ A K := by
    refine wall_of_meeting A hs K a.deck (a.axis 0) (hK (mem_range_self _)) ?_
    rw [a.translates]
    exact hK (mem_range_self _)
  rw [wallStabilizer_eq_primitive_zpowers Γ A K i g rfl] at hk
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hk
  apply Or.inr
  apply pslConjugateOrInverse_equivalence.symm
  rcases signed_power a _ n hn with h|h
  · exact ⟨g,Or.inl h⟩
  exact ⟨g,Or.inr (by rw [h]; group)⟩

include hs hd hax in
theorem descend
    (hp : ∀ e : Deck Γ, e • c = c → ∀ n : ℕ, 2 ≤ n → e ^ n ≠ d)
    (he : ∀ e : Deck Γ, e • c = c → ∀ z w : ℍ, z ∈ axisSet (d : PSL2) →
      w ∈ axisSet (d : PSL2) → (e : PSL2) • z = w → ∃ n : ℤ, e = d ^ n) :
    ∃ y : ActualSimpleOriginalCurve Γ, y.val.deck = d ∧
      ∀ i, Disjoint (pslAxisTrace Γ y.val) (pslAxisTrace Γ (A i)) ∨
        pslConjugateOrInverse y.val.deck (A i).deck := by
  have h := locate A hs c d hd hax
  have hp' (e : Deck Γ) (n : ℕ) (hn : 2 ≤ n) (hh : e ^ n = d) : False :=
    hp e (root_fixed A hs c d hax h e n hh) n hn hh
  obtain ⟨f,hf,p,hp,ht⟩ := hax
  let a : PSLAxis Γ := ⟨d,f,hf,p,hp,ht,hp'⟩
  refine ⟨⟨a,?_⟩,rfl,meeting_cut A hs c d a rfl h⟩
  intro s hs' t ht' hst
  obtain ⟨e,hest⟩ := (projection_eq_iff Γ _ _).mp hst
  have hz (v : ℝ) : f v ∈ axisSet (d : PSL2) := by
    rw [axisSet_eq_range _ f hf p hp ht]
    exact mem_range_self _
  change (e : PSL2) • f s = f t at hest
  have hfix := fixed_of_meeting A hs c d h e _ (hz s) (by rw [hest]; exact hz t)
  obtain ⟨k,hk⟩ := he e hfix _ _ (hz s) (hz t) hest
  rw [hk,Subgroup.coe_zpow,psl_zpow_smul_axis _ f p ht] at hest
  have hst' := hf.injective hest
  change s ∈ Ico 0 p at hs'
  change t ∈ Ico 0 p at ht'
  rcases lt_trichotomy k 0 with h|h|h
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right hk' hp.le,hs'.2,ht'.1]
  · simpa [h] using hst'
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  linarith [mul_le_mul_of_nonneg_right hk' hp.le,hs'.1,ht'.2]

end WP.V5.GenuineChildCut.TightBridgeDown
end
