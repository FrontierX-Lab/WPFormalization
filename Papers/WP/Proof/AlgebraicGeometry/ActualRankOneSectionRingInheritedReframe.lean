import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingInheritedPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionRingPullbackSubcover

/-! Exact coherence of original rank-one section-ring pullback in the
actual inherited frames, independent of the original covering charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry

variable {X Y : Scheme.{0}} {M : X.Modules} {N : Y.Modules}
  {ι : Type} (O : ι → X.Opens)
  (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
  (f : Y ⟶ X) (b : (Scheme.Modules.pullback f).obj M ≅ N) (hO : iSup O = ⊤)

private abbrev coeff {Z : Scheme.{0}} {J : Type} {L : Z.Modules} (A : J → Z.Opens)
    (B : ∀ i, L.over (A i) ≅ SheafOfModules.unit (Z.ringCatSheaf.over (A i)))
    (i j : J) : Γ(Z, A i ⊓ A j) := actualOpenFrameTransition A B i j

private abbrev sourceRing := actualZariskiLineSectionRing O (coeff O F)
private abbrev preimages (i : ι) := f ⁻¹ᵁ O i

private theorem preimageCover (h : iSup O = ⊤) : iSup (preimages O f) = ⊤ := by
  apply eq_top_iff.mpr
  intro y _
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show f y ∈ iSup O from h ▸ Opens.mem_top (f y))
  exact Opens.mem_iSup.mpr ⟨i, hi⟩

private abbrev pullbackCoefficients {Z W : Scheme.{0}} {J : Type} (A : J → W.Opens)
    (k : Z ⟶ W) (v : ∀ i j, Γ(W, A i ⊓ A j)) :=
  actualZariskiGluedLine_restrictTransition A v k

private abbrev compositeIdentification {Z : Scheme.{0}} {L : Z.Modules}
    (g : Z ⟶ Y) (c : (Scheme.Modules.pullback g).obj N ≅ L) :=
  ((Scheme.Modules.pullbackComp g f).app M).symm ≪≫
    (Scheme.Modules.pullback g).mapIso b ≪≫ c

private abbrev ringCongr := @actualZariskiLineSectionRing_congrTransition

section SubfamilySections

variable {σ : Type} (r : σ → ι) (cover : (⨆ j, O (r j)) = ⊤)

private theorem pullback_cast_subcover {J L : Type} (A : J → X.Opens)
    (u : ∀ i j, Γ(X, A i ⊓ A j)) (r : L → J)
    {v : ∀ i j, Γ(Y, f ⁻¹ᵁ A i ⊓ f ⁻¹ᵁ A j)}
    {w : ∀ i j, Γ(Y, f ⁻¹ᵁ A (r i) ⊓ f ⁻¹ᵁ A (r j))}
    (h : pullbackCoefficients A f u = v) (k : (fun i j => v (r i) (r j)) = w)
    (h₀ : pullbackCoefficients (A ∘ r) f (fun i j => u (r i) (r j)) = w) :
    (ringCongr k).toRingHom.comp
      ((actualZariskiLineSectionRing_subcoverHom (preimages A f) v r).comp
        ((ringCongr h).toRingHom.comp (actualZariskiLineSectionRing_pullback A u f))) =
    ((ringCongr h₀).toRingHom.comp
      (actualZariskiLineSectionRing_pullback (A ∘ r) (fun i j => u (r i) (r j)) f)).comp
        (actualZariskiLineSectionRing_subcoverHom A u r) := by
  subst v w
  exact (actualZariskiLineSectionRing_pullback_subcover A u f r).symm

private theorem subcoverFrameCoefficients :
    (fun i j => coeff (preimages O f) (actualRankOneFrame_pullback O F f b hO) (r i) (r j)) =
    coeff (preimages (O ∘ r) f)
      (actualRankOneFrame_pullback (O ∘ r) (fun j => F (r j)) f b cover) :=
  congrArg (coeff (preimages (O ∘ r) f))
    (funext (actualRankOneFrame_pullback_subcover O F f b hO r cover)).symm

/-- Retaining original charts and pulling back the actual line sections in
their normalized new frames commute on the original homogeneous ring. -/
theorem actualRankOneSectionRing_pullbackInFrames_subcover :
    (ringCongr (subcoverFrameCoefficients O F f b hO r cover)).toRingHom.comp
      ((actualZariskiLineSectionRing_subcoverHom (preimages O f)
        (coeff (preimages O f) (actualRankOneFrame_pullback O F f b hO)) r).comp
          (actualRankOneSectionRing_pullbackInFrames O F f b hO)) =
    (actualRankOneSectionRing_pullbackInFrames (O ∘ r) (fun j => F (r j)) f b cover).comp
      (actualZariskiLineSectionRing_subcoverHom O (coeff O F) r) := by
  let A := preimages O f
  let B := preimages (O ∘ r) f
  let E := actualRankOneFrame_pullback O F f b hO
  let G := actualRankOneFrame_pullback (O ∘ r) (fun j => F (r j)) f b cover
  let h := (actualRankOneFrame_pullback_transition O F f b hO).symm
  let k := subcoverFrameCoefficients O F f b hO r cover
  let h₀ := (actualRankOneFrame_pullback_transition (O ∘ r) (fun j => F (r j)) f b cover).symm
  unfold actualRankOneSectionRing_pullbackInFrames
  exact @pullback_cast_subcover X Y f ι σ O (coeff O F) r (coeff A E) (coeff B G) h k h₀

end SubfamilySections

section SameModuleReframe

private abbrev FramesOn {W : Scheme.{0}} {J : Type} (M : W.Modules) (A : J → W.Opens) :=
  ∀ j, M.over (A j) ≅ SheafOfModules.unit (W.ringCatSheaf.over (A j))

private abbrev sameModuleRingIso {W : Scheme.{0}} {T : W.Modules} {J K : Type}
    (A : J → W.Opens) (E : FramesOn T A) (B : K → W.Opens) (G : FramesOn T B)
    (hA : iSup A = ⊤) (hB : iSup B = ⊤) :=
  (actualRankOneSectionRing_isoOfSheafIso A E B G (Iso.refl T) hA hB).toRingEquiv.toRingHom

private theorem sameModuleRingIso_trans {W : Scheme.{0}} {T : W.Modules} {J K I : Type}
    (A : J → W.Opens) (E : FramesOn T A) (B : K → W.Opens) (G : FramesOn T B)
    (C : I → W.Opens) (H : FramesOn T C)
    (hA : iSup A = ⊤) (hB : iSup B = ⊤) (hC : iSup C = ⊤) :
    (sameModuleRingIso B G C H hB hC).comp (sameModuleRingIso A E B G hA hB) =
      sameModuleRingIso A E C H hA hC := by
  have h := actualRankOneSectionRing_isoOfSheafIso_comp A E B G (Iso.refl T) C H
    (Iso.refl T) hA hB hC
  rw [Iso.refl_trans] at h
  exact congrArg (fun e => e.toRingEquiv.toRingHom) h

private theorem sameModuleRingIso_congr {W : Scheme.{0}} {T : W.Modules} {J : Type}
    (A : J → W.Opens) {E G : FramesOn T A} (h : E = G) (hA : iSup A = ⊤) :
    sameModuleRingIso A E A G hA hA =
      (ringCongr (congrArg (coeff A) h)).toRingHom := by
  subst G
  exact (actualRankOneSectionRing_isoOfSheafIso_subcover A E (id : J → J) hA hA).trans
    (actualZariskiLineSectionRing_subcoverHom_id A (coeff A E))

private theorem sameModuleRingIso_pullback_subcover {σ : Type} (r : σ → ι)
    (cover : (⨆ j, O (r j)) = ⊤) :
    (sameModuleRingIso (preimages O f) (actualRankOneFrame_pullback O F f b hO)
      (preimages (O ∘ r) f) (actualRankOneFrame_pullback (O ∘ r) (fun j => F (r j)) f b cover)
      (preimageCover O f hO) (preimageCover (O ∘ r) f cover)).comp
        (actualRankOneSectionRing_pullbackInFrames O F f b hO) =
    (actualRankOneSectionRing_pullbackInFrames (O ∘ r) (fun j => F (r j)) f b cover).comp
      (sameModuleRingIso O F (O ∘ r) (fun j => F (r j)) hO cover) := by
  let A := preimages O f
  let E := actualRankOneFrame_pullback O F f b hO
  let B := A ∘ r
  let G := fun j => E (r j)
  let G' := actualRankOneFrame_pullback (O ∘ r) (fun j => F (r j)) f b cover
  let hA := preimageCover O f hO
  let hB := preimageCover (O ∘ r) f cover
  have he : G = G' := (funext (actualRankOneFrame_pullback_subcover O F f b hO r cover)).symm
  let p := actualRankOneSectionRing_pullbackInFrames O F f b hO
  let p' := actualRankOneSectionRing_pullbackInFrames (O ∘ r) (fun j => F (r j)) f b cover
  let s := actualZariskiLineSectionRing_subcoverHom O (coeff O F) r
  let s' := actualZariskiLineSectionRing_subcoverHom A (coeff A E) r
  let k := (ringCongr (subcoverFrameCoefficients O F f b hO r cover)).toRingHom
  have hSelectSource : sameModuleRingIso O F (O ∘ r) (fun j => F (r j)) hO cover = s :=
    actualRankOneSectionRing_isoOfSheafIso_subcover O F r hO cover
  have hSelectTarget : sameModuleRingIso A E B G hA hB = s' :=
    actualRankOneSectionRing_isoOfSheafIso_subcover A E r hA hB
  have hCast : sameModuleRingIso B G B G' hB hB = k :=
    sameModuleRingIso_congr B he hB
  have hTarget : (k.comp s') = sameModuleRingIso A E B G' hA hB :=
    (congrArg₂ RingHom.comp hCast.symm hSelectTarget.symm).trans
      (sameModuleRingIso_trans A E B G B G' hA hB hB)
  calc
    _ = (k.comp s').comp p := congrArg (fun a => a.comp p) hTarget.symm
    _ = k.comp (s'.comp p) := RingHom.comp_assoc p s' k
    _ = p'.comp s := actualRankOneSectionRing_pullbackInFrames_subcover O F f b hO r cover
    _ = _ := congrArg p'.comp hSelectSource.symm

set_option maxHeartbeats 650000 in
-- A sum of the actual frame families compares the two genuine subcover maps.
/-- The same original rank-one section pullback is independent of the
chosen original frame atlas, with both comparisons on the actual schemes. -/
theorem actualRankOneSectionRing_pullbackInFrames_reframe {σ : Type}
    (B : σ → X.Opens) (E : FramesOn M B) (hB : iSup B = ⊤) :
    (sameModuleRingIso (preimages O f) (actualRankOneFrame_pullback O F f b hO)
      (preimages B f) (actualRankOneFrame_pullback B E f b hB)
      (preimageCover O f hO) (preimageCover B f hB)).comp
        (actualRankOneSectionRing_pullbackInFrames O F f b hO) =
    (actualRankOneSectionRing_pullbackInFrames B E f b hB).comp
      (sameModuleRingIso O F B E hO hB) := by
  let U : ι ⊕ σ → X.Opens := Sum.elim O B
  let L : FramesOn M U := fun j => match j with
    | .inl i => F i
    | .inr i => E i
  have hU : iSup U = ⊤ := eq_top_iff.mpr
    (hO ▸ (iSup_le (fun i => le_iSup U (.inl i)) : iSup O ≤ iSup U))
  let O' := preimages O f
  let B' := preimages B f
  let U' := preimages U f
  let F' := actualRankOneFrame_pullback O F f b hO
  let E' := actualRankOneFrame_pullback B E f b hB
  let L' := actualRankOneFrame_pullback U L f b hU
  let hO' := preimageCover O f hO
  let hB' := preimageCover B f hB
  let hU' := preimageCover U f hU
  let s := sameModuleRingIso U L O F hU hO
  let t := sameModuleRingIso U L B E hU hB
  let s' := sameModuleRingIso U' L' O' F' hU' hO'
  let t' := sameModuleRingIso U' L' B' E' hU' hB'
  let φ := sameModuleRingIso O F B E hO hB
  let ψ := sameModuleRingIso O' F' B' E' hO' hB'
  let p := actualRankOneSectionRing_pullbackInFrames O F f b hO
  let q := actualRankOneSectionRing_pullbackInFrames B E f b hB
  let r := actualRankOneSectionRing_pullbackInFrames U L f b hU
  have hs : s'.comp r = p.comp s := sameModuleRingIso_pullback_subcover U L f b hU Sum.inl hO
  have ht : t'.comp r = q.comp t := sameModuleRingIso_pullback_subcover U L f b hU Sum.inr hB
  have h₀ : φ.comp s = t := sameModuleRingIso_trans U L O F B E hU hO hB
  have h₁ : ψ.comp s' = t' := sameModuleRingIso_trans U' L' O' F' B' E' hU' hO' hB'
  apply RingHom.ext
  intro x
  obtain ⟨y, hy⟩ : ∃ y, s y = x :=
    (actualRankOneSectionRing_isoOfSheafIso U L O F (Iso.refl M) hU hO).surjective x
  change ψ (p x) = q (φ x)
  calc
    ψ (p x) = ψ (p (s y)) := congrArg (fun z => ψ (p z)) hy.symm
    _ = ψ (s' (r y)) := congrArg ψ (DFunLike.congr_fun hs y).symm
    _ = t' (r y) := DFunLike.congr_fun h₁ (r y)
    _ = q (t y) := DFunLike.congr_fun ht y
    _ = q (φ (s y)) := congrArg q (DFunLike.congr_fun h₀ y).symm
    _ = q (φ x) := congrArg (fun z => q (φ z)) hy

end SameModuleReframe

section ArbitraryTarget

variable {κ : Type} (P : κ → Y.Opens) (G : FramesOn N P) (hP : iSup P = ⊤)

/-- Pullback of the original section ring along the actual scheme map
with any original frame atlas of the chosen pullback line. -/
def actualRankOneSectionRing_pullbackToFrames :
    sourceRing O F →+* actualZariskiLineSectionRing P (coeff P G) :=
  (sameModuleRingIso (preimages O f) (actualRankOneFrame_pullback O F f b hO)
    P G (preimageCover O f hO) hP).comp (actualRankOneSectionRing_pullbackInFrames O F f b hO)

/-- The reframe of inherited coefficients used for actual flat tensor
extension is the same comparison as the actual section pullback. -/
theorem actualRankOneSectionRing_pullbackToFrames_eq_reframePullback :
    actualRankOneSectionRing_pullbackToFrames O F f b hO P G hP =
    (actualRankOneSectionRing_reframePullback O F P G f b hO hP).toRingHom.comp
      (actualZariskiLineSectionRing_pullback O (coeff O F) f) :=
  rfl

/-- For an actual scheme isomorphism the existing section-ring equivalence
has the same underlying section pullback through the original frames. -/
theorem actualRankOneSectionRing_isoOfTotalIso_toRingHom [IsIso f] :
    (actualRankOneSectionRing_isoOfTotalIso O F P G f b hO hP).toRingHom =
      actualRankOneSectionRing_pullbackToFrames O F f b hO P G hP :=
  rfl

variable {Z : Scheme.{0}} {L : Z.Modules}
  (g : Z ⟶ Y) (c : (Scheme.Modules.pullback g).obj N ≅ L)
  {σ : Type} (Q : σ → Z.Opens) (H : FramesOn L Q) (hQ : iSup Q = ⊤)

set_option maxHeartbeats 650000 in
-- The overlap reframe commutes with the intermediate pullback on the joined atlas.
/-- Literal pullback of the original rank-one section rings follows
composition of the actual scheme and line maps in arbitrary original frame atlases. -/
theorem actualRankOneSectionRing_pullbackToFrames_comp :
    (actualRankOneSectionRing_pullbackToFrames P G g c hP Q H hQ).comp
        (actualRankOneSectionRing_pullbackToFrames O F f b hO P G hP) =
      actualRankOneSectionRing_pullbackToFrames O F (g ≫ f)
        (compositeIdentification f b g c) hO Q H hQ := by
  let A := preimages O f
  let E := actualRankOneFrame_pullback O F f b hO
  let hA := preimageCover O f hO
  let B := preimages A g
  let E₂ := actualRankOneFrame_pullback A E g c hA
  let hB := preimageCover A g hA
  let B' := preimages P g
  let G' := actualRankOneFrame_pullback P G g c hP
  let hB' := preimageCover P g hP
  let d := compositeIdentification f b g c
  let B₀ := preimages O (g ≫ f)
  let E₀ := actualRankOneFrame_pullback O F (g ≫ f) d hO
  let hB₀ := preimageCover O (g ≫ f) hO
  let φ := sameModuleRingIso A E P G hA hP
  let ψ := sameModuleRingIso B E₂ B' G' hB hB'
  let ρ := sameModuleRingIso B' G' Q H hB' hQ
  let θ := sameModuleRingIso B E₂ Q H hB hQ
  let θ₀ := sameModuleRingIso B₀ E₀ Q H hB₀ hQ
  let p := actualRankOneSectionRing_pullbackInFrames O F f b hO
  let q := actualRankOneSectionRing_pullbackInFrames P G g c hP
  let q' := actualRankOneSectionRing_pullbackInFrames A E g c hA
  let s := actualRankOneSectionRing_pullbackInFrames O F (g ≫ f) d hO
  let η := sameModuleRingIso B₀ E₂ B₀ E₀ hB₀ hB₀
  have hu : ψ.comp q' = q.comp φ :=
    actualRankOneSectionRing_pullbackInFrames_reframe A E g c hA P G hP
  have hv : ρ.comp ψ = θ := sameModuleRingIso_trans B E₂ B' G' Q H hB hB' hQ
  have hw : θ₀.comp η = θ := sameModuleRingIso_trans B₀ E₂ B₀ E₀ Q H hB₀ hB₀ hQ
  have hy : η.comp (q'.comp p) = s :=
    (congrArg (fun t => t.comp (q'.comp p))
      (sameModuleRingIso_congr B₀
        (funext (actualRankOneFrame_pullback_comp O F f b hO g c)) hB₀)).trans
          (actualRankOneSectionRing_pullbackInFrames_comp O F f b hO g c)
  apply RingHom.ext
  intro x
  change ρ (q (φ (p x))) = θ₀ (s x)
  calc
    ρ (q (φ (p x))) = ρ (ψ (q' (p x))) := congrArg ρ (DFunLike.congr_fun hu (p x)).symm
    _ = θ (q' (p x)) := DFunLike.congr_fun hv (q' (p x))
    _ = θ₀ (η (q' (p x))) := (DFunLike.congr_fun hw (q' (p x))).symm
    _ = θ₀ (s x) := congrArg θ₀ (DFunLike.congr_fun hy x)

end ArbitraryTarget

end WP.AlgebraicGeometry
