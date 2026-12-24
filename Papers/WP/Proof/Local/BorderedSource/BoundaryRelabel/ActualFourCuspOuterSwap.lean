import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFourEndedMarkedCompactification
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FourPunctureFrameTransposition
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCommonCuffTraceMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeRelabelling
import Papers.WP.Proof.Topology.RelativeJordanFilledTransport

/-! The actual marked four-ended comparison realizes the outer model
transposition as a relative marking of the original ambient cuff. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Set Function Topology Filter Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Topology
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open LeanEval.Topology.ClassificationOfSurfaces (SphereRepresentative)

variable {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val 4)
variable (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Δ" => l.group
local notation "π" => OrbitSurface.projection Δ
local notation "β" => peripheralCuspClassEquiv R.val l P

/-- In the exact marked 0,4 plane chart, the actual replacement is
carried by a transposition of the two named outer finite cusp slots. -/
theorem original_four_cusp_outer_swap_matches_actual_cuff
    (hf : OrbitSurface.area Δ univ ≠ ⊤)
    (a b : PSLAxis R.val)
    (ha : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period))
    (hb : InjOn (projection R.val ∘ b.axis) (Ico 0 b.period))
    (B : OrbitSurface Δ ≃ₜ fourPuncturePlane) (q : SphereRepresentative)
    (E : ℂ ≃ₜ ℂ) (h₀ : ‖E.symm 0‖ < 1) (h₁ : ‖E.symm 1‖ < 1) (hN : 1 < ‖E.symm (-1)‖)
    (hOldTrace : (Subtype.val ∘ B ∘ π) '' axisWall a = leftFourPunctureCircle)
    (hNewTrace : (Subtype.val ∘ B ∘ π) '' axisWall b = E '' sphere (0:ℂ) 1) :
    ∃ (j : Fin 4 ≃ Fin 4) (F : FilledPoint Δ ≃ₜ SphereRepresentative)
      (r : PeripheralRelabelling P (Equiv.swap (j 0) (j 2))) (s : ℤ),
      (s = 1 ∨ s = -1) ∧ r.deck a.deck = b.deck^s ∧ r.lift '' axisWall a = axisWall b ∧
      (∀ y, F (oldPoint Δ y) = ((sphereComplementPlane q).symm (B y).val).val) ∧
      (∀ i : Fin 3, F (newPoint Δ (β (j i.castSucc))) =
        ((sphereComplementPlane q).symm (fourPunctureFiniteMark i)).val) ∧
      F (newPoint Δ (β (j (Fin.last 3)))) = q := by
  classical
  obtain ⟨F,e,hOld,hMark,hLast⟩ := actual_filled_cofinite_four_puncture_labels Δ hf B q
  let j := e.trans (peripheralCuspClassEquiv R.val l P).symm
  let u : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  let σ : Equiv.Perm (Fin 4) := Equiv.swap (j 0) (j 2)
  have hu (i : Fin 4) : σ (j i) = j (u i) := by
    have h : (j.symm.trans u).trans j = σ := Equiv.symm_trans_swap_trans 0 2 j
    rw [←h]
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  have hβ (i : Fin 4) : β (j i) = e i := (peripheralCuspClassEquiv R.val l P).apply_symm_apply _
  let Q := sphereComplementPlane q
  let o := F.symm q
  let A : ({z : FilledPoint Δ // z ≠ o}) ≃ₜ ℂ :=
    (F.subtype (fun z => by
      change z ≠ o ↔ F z ≠ q
      simpa only [o,F.apply_symm_apply] using
        (not_congr (show z = o ↔ F z = F o from F.injective.eq_iff.symm)))).trans Q
  have hRead (y : OrbitSurface Δ) :
      ∃ hy : oldPoint Δ y ≠ o, A ⟨oldPoint Δ y,hy⟩ = (B y).val := by
    have hEq := hOld y
    have hy : oldPoint Δ y ≠ o := by
      intro h
      rw [h] at hEq
      change F (F.symm q) = _ at hEq
      rw [F.apply_symm_apply] at hEq
      exact (Q.symm (B y).val).property hEq.symm
    refine ⟨hy,?_⟩
    change Q ⟨F (oldPoint Δ y),_⟩ = _
    rw [show (⟨F (oldPoint Δ y),_⟩ : ({q}ᶜ : Set SphereRepresentative)) = Q.symm (B y).val from
      Subtype.ext hEq,Q.apply_symm_apply]
  have hFinite (i : Fin 3) :
      ∃ hi : newPoint Δ (e i.castSucc) ≠ o,
        A ⟨newPoint Δ (e i.castSucc),hi⟩ = fourPunctureFiniteMark i := by
    have hEq := hMark i
    have hi : newPoint Δ (e i.castSucc) ≠ o := by
      intro h
      rw [h] at hEq
      change F (F.symm q) = _ at hEq
      rw [F.apply_symm_apply] at hEq
      exact (Q.symm (fourPunctureFiniteMark i)).property hEq.symm
    refine ⟨hi,?_⟩
    change Q ⟨F (newPoint Δ (e i.castSucc)),_⟩ = _
    rw [show (⟨F (newPoint Δ (e i.castSucc)),_⟩ : ({q}ᶜ : Set SphereRepresentative)) =
      Q.symm (fourPunctureFiniteMark i) from Subtype.ext hEq,Q.apply_symm_apply]
  obtain ⟨H,K,hK,hFix,hMarks,hCuff⟩ := four_puncture_frame_outer_transposition E h₀ h₁ hN
  obtain ⟨G,hO,hG⟩ := WP.Topology.exists_homeomorph_extending_compactly_supported_punctured_chart
    o A H K hK hFix
  have hU (i : Fin 3) : u i.castSucc = (Equiv.swap (0 : Fin 3) 2 i).castSucc := by
    fin_cases i <;> decide
  have hULast : u (Fin.last 3) = Fin.last 3 := by decide
  have hCenters (k : Fin 4) : G (newPoint Δ (β k)) = newPoint Δ (β (σ k)) := by
    obtain ⟨k,rfl⟩ := j.surjective k
    rw [hu,hβ,hβ]
    refine Fin.lastCases ?_ (fun i => ?_) k
    · rw [hULast]
      have hk : newPoint Δ (e (Fin.last 3)) = o := F.injective (hLast.trans (F.apply_symm_apply _).symm)
      rwa [hk]
    · rw [hU]
      obtain ⟨hi,hI⟩ := hFinite i
      obtain ⟨hj,hJ⟩ := hFinite (Equiv.swap 0 2 i)
      rw [show G (newPoint Δ (e i.castSucc)) = _ from hG ⟨_,hi⟩,hI,hMarks i,←hJ]
      exact congrArg Subtype.val (A.symm_apply_apply ⟨_,hj⟩)
  have hSet : fourPuncturePlane = (range fourPunctureFiniteMark)ᶜ :=
    finite_marked_complement.symm
  have hPres (z : ℂ) : z ∈ fourPuncturePlane ↔ H z ∈ fourPuncturePlane := by
    rw [hSet]
    apply not_congr
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨Equiv.swap 0 2 i,(hMarks i).symm⟩
    · rintro ⟨i,hi⟩
      obtain ⟨i,rfl⟩ := (Equiv.swap (0 : Fin 3) 2).surjective i
      exact ⟨i,H.injective ((hMarks i).trans hi)⟩
  let U := H.subtype hPres
  let f := (B.trans U).trans B.symm
  have hfPlane (y : OrbitSurface Δ) : (B (f y)).val = H (B y).val :=
    congrArg Subtype.val (B.apply_symm_apply (U (B y)))
  have hfOld (y : OrbitSurface Δ) : G (oldPoint Δ y) = oldPoint Δ (f y) := by
    obtain ⟨hy,hY⟩ := hRead y
    obtain ⟨hf,hF⟩ := hRead (f y)
    rw [show G (oldPoint Δ y) = _ from hG ⟨_,hy⟩,hY,←hfPlane,←hF]
    exact congrArg Subtype.val (A.symm_apply_apply ⟨_,hf⟩)
  let Z := K ∪ range fourPunctureFiniteMark
  obtain ⟨M,hM⟩ := ((hK.union (finite_range fourPunctureFiniteMark).isCompact).image continuous_norm).bddAbove
  let w : ℂ := ((|M|+1 : ℝ) : ℂ)
  have hw : w ∉ Z := by
    intro h
    have h' := hM (mem_image_of_mem _ h)
    change ‖((|M|+1 : ℝ) : ℂ)‖ ≤ M at h'
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)] at h'
    linarith only [h',le_abs_self M]
  let y := B.symm ⟨w,by rw [hSet]; exact fun h => hw (Or.inr h)⟩
  obtain ⟨x,hx⟩ := OrbitSurface.projection_surjective Δ y
  have hB : (B y).val = w := congrArg Subtype.val (B.apply_symm_apply _)
  have hNear : ∀ᶠ v in nhds (π x), f v = v := by
    rw [hx]
    have hEnc : Continuous (fun v : OrbitSurface Δ => (B v).val) := continuous_subtype_val.comp B.continuous
    have hy : (B y).val ∈ Kᶜ := by rw [hB]; exact fun hy => hw (Or.inl hy)
    filter_upwards [(hK.isClosed.isOpen_compl.preimage hEnc).mem_nhds hy] with v hv
    apply B.injective
    apply Subtype.ext
    exact (hfPlane v).trans (hFix hv)
  obtain ⟨r,hr⟩ := peripheralRelabelling_of_filled_homeomorph P l σ G f x hNear hfOld hCenters
  have hImage : (Subtype.val ∘ B ∘ π) '' (r.lift '' axisWall a) =
      (Subtype.val ∘ B ∘ π) '' axisWall b := by
    rw [hNewTrace,←hCuff,←hOldTrace,image_image,image_image]
    exact image_congr (fun z _ => (congrArg (fun v : OrbitSurface Δ => (B v).val)
      (hr z)).trans (hfPlane (π z)))
  have hInj : Injective (Subtype.val ∘ B) := Subtype.val_injective.comp B.injective
  have hπ : π '' (r.lift '' axisWall a) = π '' axisWall b := hInj.image_injective
    (by simpa only [image_image,Function.comp_def] using hImage)
  have hTrace : (projection R.val ∘ r.lift) '' axisWall a = curveTrace b := by
    have h := congrArg (fun S : Set (OrbitSurface Δ) => liftHomeomorph R.val l '' S) hπ
    have he (z : ℍ) : liftHomeomorph R.val l (π z) = projection R.val z := rfl
    simpa only [image_image,curveTrace,Function.comp_def,axisWall,he] using h
  obtain ⟨d,s,hs,hDeck,hWall⟩ := original_marked_cuff_wall_transport_of_trace
    R.val l a b ha hb r.lift r.deck r.lift_equivariant hTrace
  let r' := r.atDeckLift d
  have hd : r'.deck a.deck = b.deck^s := by
    simp only [r',PeripheralRelabelling.atDeckLift,MulEquiv.trans_apply,MulAut.conj_apply,inv_inv,hDeck]
    group
  have hwall : r'.lift '' axisWall a = axisWall b := by
    change (fun z => (d : PSL2)⁻¹ • r.lift z) '' axisWall a = _
    rw [←image_image,hWall,image_image]
    simp only [inv_smul_smul,image_id']
  exact ⟨j,F,r',s,hs,hd,hwall,hOld,fun i => by rw [hβ]; exact hMark i,by rw [hβ]; exact hLast⟩

#print axioms original_four_cusp_outer_swap_matches_actual_cuff

end WP.V5.BoundaryRelabelProposal
