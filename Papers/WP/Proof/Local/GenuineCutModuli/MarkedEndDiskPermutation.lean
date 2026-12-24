import Papers.WP.Proof.Local.GenuineCutModuli.MarkedEndDiskGerm
import Papers.WP.Proof.Local.GenuineCutModuli.MarkedEndDiskRadius

/-! A marked-center homeomorphism of the actual filled surface can be
made to transport the original fixed-depth disks with their prescribed labels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Set Function Metric Filter _root_.Topology
open scoped Topology

namespace WP.Topology.RelativeHomeomorphGerm

/-- Disjoint supports allow finitely many exact local homeomorphisms to be
used simultaneously, with pointwise agreement even on their boundary. -/
theorem exists_homeomorph_matching_disjoint_supports {X ι : Type*}
    [TopologicalSpace X] [Finite ι] (A : ι → Set X) (G : ι → X ≃ₜ X)
    (hDis : Pairwise fun i j => Disjoint (A i) (A j))
    (hFix : ∀ i, EqOn (G i) id (A i)ᶜ) :
    ∃ H : X ≃ₜ X, EqOn H id (⋃ i, A i)ᶜ ∧ ∀ i, EqOn H (G i) (A i) := by
  classical
  let := Fintype.ofFinite ι
  let H (L : List ι) := L.foldr (fun i h => h.trans (G i)) (Homeomorph.refl X)
  have hPres (i : ι) {x : X} (hx : x ∈ A i) : G i x ∈ A i := by
    by_contra hh
    have he : G i (G i x) = G i x := hFix i hh
    have hE : G i x = x := (G i).injective he
    exact hh (hE.symm ▸ hx)
  have hOut (L : List ι) (x : X) (hx : ∀ i ∈ L, x ∉ A i) : H L x = x := by
    induction L with
    | nil => rfl
    | cons j L ih =>
      change G j (H L x) = x
      rw [ih (fun i hi => hx i (List.mem_cons_of_mem j hi))]
      exact hFix j (hx j (List.mem_cons_self))
  have hOn (L : List ι) (hL : L.Nodup) (i : ι) (hi : i ∈ L) {x : X} (hx : x ∈ A i) :
      H L x = G i x := by
    induction L with
    | nil => simp at hi
    | cons j L ih =>
      change G j (H L x) = G i x
      obtain ⟨hj,hN⟩ := List.nodup_cons.mp hL
      rcases List.mem_cons.mp hi with rfl | hi
      · rw [hOut L x]
        intro k hk h
        have hNe : i ≠ k := fun he => hj (by simpa only [he] using hk)
        exact Set.disjoint_left.mp (hDis hNe) hx h
      · rw [ih hN hi]
        have hNe : j ≠ i := fun he => hj (by simpa only [he] using hi)
        exact hFix j (fun hz => Set.disjoint_left.mp (hDis hNe) hz (hPres i hx))
  let L : List ι := Finset.univ.toList
  have hL : L.Nodup := Finset.nodup_toList _
  have hMem (i : ι) : i ∈ L := Finset.mem_toList.mpr (Finset.mem_univ i)
  refine ⟨H L,fun x hx => hOut L x (fun i _ hi => hx (mem_iUnion.mpr ⟨i,hi⟩)),
    fun i x hx => hOn L hL i (hMem i) hx⟩

/-- The endpoints cover corresponding exact marked closed disks, with one
finite simultaneous adjustment supported inside their prescribed collars. -/
theorem exists_homeomorph_matching_marked_end_disks {X ι : Type*}
    [TopologicalSpace X] [T2Space X] [Finite ι]
    (p : ι → OpenPartialHomeomorph ℂ X) (a R : ι → ℝ)
    (ha : ∀ i, 0 < a i) (hR : ∀ i, a i < R i)
    (hChart : ∀ i, closedBall (0 : ℂ) (R i) ⊆ (p i).source)
    (hDis : Pairwise fun i j => Disjoint
      (p i '' closedBall (0 : ℂ) (R i)) (p j '' closedBall (0 : ℂ) (R j)))
    (σ : Equiv.Perm ι) (f : X ≃ₜ X)
    (hCenter : ∀ i, f (p i 0) = p (σ i) 0)
    (P : Set X)
    (hP : ∀ i, Disjoint P (p i '' closedBall (0 : ℂ) (R i)))
    (hf : EqOn f id P) :
    ∃ H : X ≃ₜ X, EqOn H id P ∧
      ∀ i, H '' (p i '' closedBall (0 : ℂ) (a i)) =
        p (σ i) '' closedBall (0 : ℂ) (a (σ i)) := by
  classical
  let A (i : ι) := p i '' closedBall (0 : ℂ) (R i)
  let B (i : ι) (b : ℝ) := p i '' closedBall (0 : ℂ) b
  let U (i : ι) := p i '' ball (0 : ℂ) (R i)
  have hRpos (i : ι) : 0 < R i := (ha i).trans (hR i)
  have hSource (i : ι) : (0 : ℂ) ∈ (p i).source :=
    hChart i (mem_closedBall_self (hRpos i).le)
  have hUA (i : ι) : U i ⊆ A i := image_mono ball_subset_closedBall
  have hU (i : ι) : IsOpen (U i) :=
    ((p i).isOpen_image_iff_of_subset_source (ball_subset_closedBall.trans (hChart i))).mpr isOpen_ball
  have h0 (i : ι) : p i 0 ∈ U i := ⟨0,mem_ball_self (hRpos i),rfl⟩
  choose G K s _ hK hG hs hNear using fun i =>
    exists_compact_change_matching_signed_end_germ (p i) (p (σ i)) f (U (σ i)) (hU (σ i))
      (hSource i) (hSource (σ i)) (hCenter i) (h0 (σ i))
  have hG' (i : ι) : EqOn (G i) id (A (σ i))ᶜ :=
    (hG i).mono (compl_subset_compl.mpr ((hK i).trans (hUA (σ i))))
  obtain ⟨M,hMOut,hMIn⟩ := exists_homeomorph_matching_disjoint_supports
    (fun i => A (σ i)) G (fun _ _ hij => hDis (fun he => hij (σ.injective he))) hG'
  have hMapNear (i : ι) : ∀ᶠ z in 𝓝 (0 : ℂ),
      M (f (p i z)) = p (σ i) (PlanarDiskCollarGerm.signMap (s i) 0 z) := by
    have hc : ContinuousAt (fun z => f (p i z)) 0 :=
      f.continuous.continuousAt.comp ((p i).continuousAt (hSource i))
    have hpre : ∀ᶠ z in 𝓝 (0 : ℂ), f (p i z) ∈ U (σ i) :=
      hc.eventually ((hU _).mem_nhds (by
        change f (p i 0) ∈ U (σ i)
        rw [hCenter]
        exact h0 (σ i)))
    filter_upwards [hpre,hNear i] with z hz hh
    exact (hMIn i (hUA _ hz)).trans hh
  have hSmall (i : ι) : ∃ b : ℝ, 0 < b ∧ b < a i ∧ b < a (σ i) ∧
      ∀ z ∈ closedBall (0 : ℂ) b,
        M (f (p i z)) = p (σ i) (PlanarDiskCollarGerm.signMap (s i) 0 z) := by
    obtain ⟨d,hd,hD⟩ := Metric.mem_nhds_iff.mp (hMapNear i)
    let b := min d (min (a i) (a (σ i))) / 2
    have hb := lt_min hd (lt_min (ha i) (ha (σ i)))
    have hbd (h : min d (min (a i) (a (σ i))) ≤ d) : b < d :=
      (half_lt_self hb).trans_le h
    refine ⟨b,half_pos hb,(half_lt_self hb).trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      (half_lt_self hb).trans_le ((min_le_right _ _).trans (min_le_right _ _)),
      fun z hz => hD (closedBall_subset_ball (hbd (min_le_left _ _)) hz)⟩
  choose b hb hbA hbB hbEq using hSmall
  have hSmallImage (i : ι) : (f.trans M) '' B i (b i) = B (σ i) (b i) := by
    apply Subset.antisymm
    · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
      rw [Homeomorph.trans_apply,hbEq i z hz]
      refine ⟨_,?_ ,rfl⟩
      simpa only [mem_closedBall_zero_iff,PlanarDiskCollarGerm.signMap_norm] using hz
    · rintro _ ⟨z,hz,rfl⟩
      let e := PlanarDiskCollarGerm.signMap (s i) 0
      have hzn : e.symm z ∈ closedBall (0 : ℂ) (b i) := by
        rw [mem_closedBall_zero_iff] at hz ⊢
        have hNorm := PlanarDiskCollarGerm.signMap_norm (s i) 0 (e.symm z)
        change ‖e (e.symm z)‖ = ‖e.symm z‖ at hNorm
        rw [e.apply_symm_apply] at hNorm
        rwa [← hNorm]
      refine ⟨p i (e.symm z),⟨e.symm z,hzn,rfl⟩,?_⟩
      rw [Homeomorph.trans_apply,hbEq i _ hzn,e.apply_symm_apply]
  choose L hLO hLD using fun i =>
    exists_marked_chart_disk_rescale (p i) (a i) (b i) (R i) (ha i) (hb i) (hR i)
      ((hbA i).trans (hR i)) (hChart i)
  choose N hNO hND using fun i =>
    exists_marked_chart_disk_rescale (p (σ i)) (b i) (a (σ i)) (R (σ i)) (hb i)
      (ha (σ i)) ((hbB i).trans (hR (σ i))) (hR (σ i)) (hChart (σ i))
  obtain ⟨S,hSOut,hSIn⟩ := exists_homeomorph_matching_disjoint_supports A L hDis hLO
  obtain ⟨T,hTOut,hTIn⟩ := exists_homeomorph_matching_disjoint_supports (fun i => A (σ i)) N
    (fun _ _ hij => hDis (fun he => hij (σ.injective he))) hNO
  have hSub (i : ι) (c : ℝ) (hc : c ≤ R i) : B i c ⊆ A i :=
    image_mono (closedBall_subset_closedBall hc)
  refine ⟨S.trans ((f.trans M).trans T),?_,fun i => ?_⟩
  · intro x hx
    have hOut : x ∈ (⋃ i, A i)ᶜ :=
      fun hh => by
        obtain ⟨i,hi⟩ := mem_iUnion.mp hh
        exact Set.disjoint_left.mp (hP i) hx hi
    have hOutσ : x ∈ (⋃ i, A (σ i))ᶜ :=
      fun hh => by
        obtain ⟨i,hi⟩ := mem_iUnion.mp hh
        exact hOut (mem_iUnion.mpr ⟨σ i,hi⟩)
    change T (M (f (S x))) = x
    simp only [hSOut hOut,hf hx,hMOut hOutσ,hTOut hOutσ,id_eq]
  · have hS (i : ι) : S '' B i (a i) = B i (b i) :=
      ((hSIn i).mono (hSub i (a i) (hR i).le)).image_eq.trans (hLD i)
    have hT (i : ι) : T '' B (σ i) (b i) = B (σ i) (a (σ i)) :=
      ((hTIn i).mono (hSub (σ i) (b i) ((hbB i).trans (hR (σ i))).le)).image_eq.trans (hND i)
    change (T ∘ (f.trans M) ∘ S) '' B i (a i) = B (σ i) (a (σ i))
    rw [image_comp,image_comp,hS,hSmallImage,hT]

end WP.Topology.RelativeHomeomorphGerm
