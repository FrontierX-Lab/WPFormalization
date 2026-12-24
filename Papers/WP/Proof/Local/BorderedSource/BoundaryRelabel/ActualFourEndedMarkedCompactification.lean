import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedFourPunctureReplacement
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFilledReferenceSphere
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingleCuffGeodesicCrossings

/-! The actual marked four-ended plane chart extends to the native
filled reference, retaining all three finite model marks and infinity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Function Topology Metric
open scoped UpperHalfPlane MatrixGroups Manifold

namespace WP.V5.BoundaryRelabelProposal

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.BorderedSource
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.Topology WP.Topology.StandardOrientable
open LeanEval.Topology.ClassificationOfSurfaces (SphereRepresentative)

/-- The complement of the exact three finite model markers is the four-puncture plane. -/
theorem finite_marked_complement :
    (range fourPunctureFiniteMark)ᶜ = fourPuncturePlane := by
  ext z
  constructor
  · intro h
    exact ⟨fun e => h ⟨0,e.symm⟩,fun e => h ⟨1,e.symm⟩,fun e => h ⟨2,e.symm⟩⟩
  · intro hz
    rintro ⟨j,rfl⟩
    fin_cases j
    · exact hz.1 rfl
    · exact hz.2.1 rfl
    · exact hz.2.2 rfl

/-- The filled reference comparison extends the given four-puncture
chart itself. It identifies the native cusp centers with exactly its
three finite marks and its distinguished point at infinity. -/
theorem actual_filled_cofinite_four_puncture_plane
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (hf : OrbitSurface.area Δ univ ≠ ⊤)
    (B : OrbitSurface Δ ≃ₜ fourPuncturePlane) (q : SphereRepresentative) :
    let Q := sphereComplementPlane q
    let m (z : ℂ) := (Q.symm z).val
    ∃ E : FilledPoint Δ ≃ₜ SphereRepresentative,
      (∀ y, E (oldPoint Δ y) = m (B y).val) ∧
      E '' AddedCenters Δ = {q} ∪ m '' range fourPunctureFiniteMark := by
  let _ : CompactSpace (FilledPoint Δ) := actual_cofinite_filling_compact Δ hf
  let _ : Finite (ParabolicCuspClass Δ) := finite_parabolicCuspClass Δ hf
  let A := AddedCenters Δ
  let Q := sphereComplementPlane q
  let m (z : ℂ) := (Q.symm z).val
  let C := {q} ∪ m '' range fourPunctureFiniteMark
  have hAf : A.Finite := finite_range _
  have hCf : C.Finite := (finite_singleton q).union ((finite_range fourPunctureFiniteMark).image m)
  have hA : ConnectedPunctureBasis A := connectedPunctureBasis_of_complex_charts hAf
    (fun a _ => ⟨chartAt ℂ a,mem_chart_source ℂ a⟩)
  have hC : ConnectedPunctureBasis C := connectedPunctureBasis_of_complex_charts hCf
    (fun a _ => sphere_has_complex_chart a)
  let J : OrbitSurface Δ ≃ₜ (Aᶜ : Set (FilledPoint Δ)) :=
    (oldPoint_isOpenEmbedding Δ).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (by
      change range (oldPoint Δ) = (AddedCenters Δ)ᶜ
      rw [addedCenters_eq_compl_old,compl_compl]))
  have hPred (x : ℂ) : x ∈ fourPuncturePlane ↔ m x ∉ C := by
    rw [←finite_marked_complement]
    constructor
    · intro h hx
      rcases hx with hx | ⟨u,hu,he⟩
      · exact (Q.symm x).property hx
      · exact h ((Q.symm.injective (Subtype.ext he)) ▸ hu)
    · intro h hx
      exact h (Or.inr ⟨x,hx,rfl⟩)
  let D : fourPuncturePlane ≃ₜ (Cᶜ : Set SphereRepresentative) :=
    (Q.symm.subtype hPred).trans (by
      let h : {p : ({q}ᶜ : Set SphereRepresentative) // p.val ∉ C} ≃
          (Cᶜ : Set SphereRepresentative) :=
        { toFun := fun y => ⟨y.val.val,y.property⟩
          invFun := fun y => ⟨⟨y.val,fun he => y.property (Or.inl he)⟩,y.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact { toEquiv := h
              continuous_toFun := continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk _
              continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ })
  obtain ⟨E,hOld,hMarks⟩ := homeomorph_extending_finite_punctures hAf hCf hA hC
    ((J.symm.trans B).trans D)
  refine ⟨E,fun y => ?_,hMarks⟩
  have h := hOld (J y)
  change E (oldPoint Δ y) = (D (B (J.symm (J y)))).val at h
  rw [J.symm_apply_apply] at h
  exact h

/-- A given actual four-puncture chart indexes its genuine cusp
centers by the three finite markers followed by infinity. -/
theorem actual_filled_cofinite_four_puncture_labels
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (hf : OrbitSurface.area Δ univ ≠ ⊤)
    (B : OrbitSurface Δ ≃ₜ fourPuncturePlane) (q : SphereRepresentative) :
    let Q := sphereComplementPlane q
    let m (z : ℂ) := (Q.symm z).val
    ∃ (E : FilledPoint Δ ≃ₜ SphereRepresentative) (e : Fin 4 ≃ ParabolicCuspClass Δ),
      (∀ y, E (oldPoint Δ y) = m (B y).val) ∧
      (∀ i : Fin 3, E (newPoint Δ (e i.castSucc)) = m (fourPunctureFiniteMark i)) ∧
      E (newPoint Δ (e (Fin.last 3))) = q := by
  obtain ⟨E,hOld,hMarks⟩ := actual_filled_cofinite_four_puncture_plane Δ hf B q
  let Q := sphereComplementPlane q
  let m (z : ℂ) := (Q.symm z).val
  let M (i : Fin 4) : SphereRepresentative := Fin.lastCases q (fun j : Fin 3 => m (fourPunctureFiniteMark j)) i
  have hM : Injective M := by
    intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _
        rfl
      · intro h
        have hNe : m (fourPunctureFiniteMark j') ≠ q := (Q.symm _).property
        exact (hNe (by simpa only [M,Fin.lastCases_last,Fin.lastCases_castSucc] using h.symm)).elim
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro h
        have hNe : m (fourPunctureFiniteMark i') ≠ q := (Q.symm _).property
        exact (hNe (by simpa only [M,Fin.lastCases_last,Fin.lastCases_castSucc] using h)).elim
      · intro h
        apply congrArg Fin.castSucc
        apply finiteMark_injective
        apply Q.symm.injective
        apply Subtype.ext
        simpa only [M,Fin.lastCases_castSucc] using h
  have hMR : range M = {q} ∪ m '' range fourPunctureFiniteMark := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      refine Fin.lastCases ?_ (fun i => ?_) i
      · exact Or.inl rfl
      · exact Or.inr ⟨fourPunctureFiniteMark i,mem_range_self i,by simp only [M,Fin.lastCases_castSucc]⟩
    · rintro (rfl | ⟨_,⟨i,rfl⟩,rfl⟩)
      · exact ⟨Fin.last 3,rfl⟩
      · exact ⟨i.castSucc,by simp only [M,Fin.lastCases_castSucc]⟩
  have hR : range M = range (E ∘ newPoint Δ) := by
    rw [hMR,range_comp]
    exact hMarks.symm
  let a := Equiv.ofInjective (E ∘ newPoint Δ) (E.injective.comp Sum.inr_injective)
  let e := (Equiv.ofInjective M hM).trans ((Homeomorph.setCongr hR).toEquiv.trans a.symm)
  have hRead (i : Fin 4) : E (newPoint Δ (e i)) = M i := by
    have h := congrArg Subtype.val (a.apply_symm_apply ((Homeomorph.setCongr hR).toEquiv
      (Equiv.ofInjective M hM i)))
    exact h
  exact ⟨E,e,hOld,fun i => by simpa only [M,Fin.lastCases_castSucc] using hRead i.castSucc,
    hRead (Fin.last 3)⟩

#print axioms actual_filled_cofinite_four_puncture_plane
#print axioms actual_filled_cofinite_four_puncture_labels

end WP.V5.BoundaryRelabelProposal
