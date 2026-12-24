import Papers.WP.Proof.Geometry.Classical.CompactMarkedParabolicPantsTransport
import Papers.WP.Proof.Spectral.CriticalMatching.FunnelSmoothFamily.LiteralFamilyData

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.MarkedQuotientTransport
open _root_.Topology Set WP.V5.Local WP.V5.Local.Representation
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Stage1.FunnelSmoothFamily WP.V5.Stage1.MarkedPantsFamilyProposal
open WP.V5.Stage1.MarkedPantsTransportClassical
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

theorem literal_pair_representation (w : ℝ) :
    pairRepresentation (parabolicA w) (parabolicB w)=sourceHom w := rfl

theorem literal_pair_effective (w : ℝ) :
    pairEffectiveGroup (parabolicA w) (parabolicB w)=(sourcePSLHom w).range := by
  delta pairEffectiveGroup sourcePSLHom
  rw [literal_pair_representation]
  ext x
  constructor
  · rintro ⟨y,⟨g,hg⟩,he⟩
    exact ⟨g,by rw [MonoidHom.comp_apply,hg];exact he⟩
  · rintro ⟨g,hg⟩
    exact ⟨sourceHom w g,⟨g,rfl⟩,hg⟩

/-- The normal compact supplier is genuinely instantiated with the original
A/B matrices and the proved smoothly normalized period-one cusp frames.
No family transport conclusion is assumed as a field. -/
theorem literal_compact_marking (w₀ : ℝ) (hw₀ : 2<w₀)
    (K K₀ : Set ℍ) (hK : IsCompact K) (hK₀ : IsCompact K₀)
    (hcore : K₀ ⊆ interior (CoreCover.coreDomain (sourcePSLHom w₀).range))
    (a b : ℝ) (ha : cuspCutHeight 1 (1/4)<a) (hab : a<b) :
  ∃ (r : ℝ) (U : Set ℍ) (φ ψ : ℝ → ℍ → ℍ),
        0<r ∧ Ioo (w₀-r) (w₀+r) ⊆ Ioi 2 ∧ IsOpen U ∧
        K ∪ K₀ ∪ framedCompactBand (firstCuspFrame w₀) a b ⊆ U ∧
        (∀ g : FreeGroup Bool, ∀ z∈U,
          sourceHom w₀ g • z∈U) ∧
        (∀ z∈U, φ w₀ z=z) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (fun (p : ℝ × ℂ) => planeExpression (φ p.1) p.2)
          (Ioo (w₀-r) (w₀+r) ×ˢ ((↑) '' U : Set ℂ)) ∧
        IsOpen {p : ℝ × ℂ | p.1∈Ioo (w₀-r) (w₀+r) ∧
          ∃ z∈U, (φ p.1 z : ℂ)=p.2} ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (fun (p : ℝ × ℂ) => planeExpression (ψ p.1) p.2)
          {p : ℝ × ℂ | p.1∈Ioo (w₀-r) (w₀+r) ∧ ∃ z∈U, (φ p.1 z : ℂ)=p.2} ∧
        (∀ s∈Ioo (w₀-r) (w₀+r),
          IsOpenEmbedding (fun z : U => φ s z.val) ∧
          (∀ z∈U, ψ s (φ s z)=z) ∧
          (∀ z∈φ s '' U, ψ s z∈U ∧ φ s (ψ s z)=z) ∧
          (∀ g : FreeGroup Bool, ∀ z∈U,
            φ s (sourceHom w₀ g • z)=
              sourceHom s g • φ s z) ∧
          φ s '' K₀ ⊆ interior (CoreCover.coreDomain ((sourcePSLHom s).range)) ∧
          (∀ x∈Icc (0:ℝ) 1, ∀ h∈Icc a b,
            φ s (firstCuspFrame w₀ • horizontalCoordinates.symm (x,h))=
              firstCuspFrame s • horizontalCoordinates.symm (x,h))) := by
  obtain ⟨hXa,hYa,hPa,hQa,hN⟩ := literal_pair_normal_family_data
  have hX (i j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : ℝ => parabolicA w i j) (Ioi 2) := (hXa i j).of_le le_top
  have hY (i j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : ℝ => parabolicB w i j) (Ioi 2) := (hYa i j).of_le le_top
  have hP (i j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : ℝ => firstCuspFrame w i j) (Ioi 2) := (hPa i j).of_le le_top
  have hQ (i j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : ℝ => secondCuspFrame w i j) (Ioi 2) := (hQa i j).of_le le_top
  have hpair : ∀ w, pairRepresentation (parabolicA w) (parabolicB w)=sourceHom w :=
    literal_pair_representation
  have hdisc : ∀ w∈Ioi (2:ℝ), DiscreteTopology (pairRepresentation (parabolicA w) (parabolicB w)).range := by
    intro w hw
    rw [hpair,←twoParabolicSLGroup_eq_range]
    exact (hN w hw).2.2.2.2.1
  have hfree : ∀ w∈Ioi (2:ℝ), IsCancelSMul (pairRepresentation (parabolicA w) (parabolicB w)).range ℍ := by
    intro w hw
    rw [hpair,←twoParabolicSLGroup_eq_range]
    exact (hN w hw).2.2.2.2.2
  have hcore' : K₀ ⊆ interior (CoreCover.coreDomain
      (pairEffectiveGroup (parabolicA w₀) (parabolicB w₀))) := by
    rw [literal_pair_effective]
    exact hcore
  have ht := compact_marked_parabolic_pants_transport (Ioi 2) isOpen_Ioi
    parabolicA parabolicB firstCuspFrame secondCuspFrame hX hY hP hQ
    (fun w hw => (hN w hw).1) (fun w hw => (hN w hw).2.1)
    (fun w hw => (hN w hw).2.2.1)
    (fun w hw => by rw [hpair]; exact (hN w hw).2.2.2.1)
    hdisc hfree w₀ hw₀ K K₀ hK hK₀ hcore' a b ha hab
  simpa only [literal_pair_representation,literal_pair_effective] using ht

/-- Physical waist parameters, with the original s>0 domain and the same
literal A/B group. The normalized cusp frames are the proved original ones. -/
theorem physical_compact_marking (s₀ : ℝ) (hs₀ : 0<s₀)
    (K K₀ : Set ℍ) (hK : IsCompact K) (hK₀ : IsCompact K₀)
    (hcore : K₀ ⊆ interior (CoreCover.coreDomain
      (sourcePSLHom (2*Real.cosh (s₀/4))).range))
    (a b : ℝ) (ha : cuspCutHeight 1 (1/4)<a) (hab : a<b) :
  ∃ (r : ℝ) (U : Set ℍ) (φ ψ : ℝ → ℍ → ℍ),
        0<r ∧ Ioo (s₀-r) (s₀+r) ⊆ Ioi 0 ∧ IsOpen U ∧
        K ∪ K₀ ∪ framedCompactBand (firstCuspFrame (2*Real.cosh (s₀/4))) a b ⊆ U ∧
        (∀ g : FreeGroup Bool, ∀ z∈U,
          sourceHom (2*Real.cosh (s₀/4)) g • z∈U) ∧
        (∀ z∈U, φ s₀ z=z) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (fun (p : ℝ × ℂ) => planeExpression (φ p.1) p.2)
          (Ioo (s₀-r) (s₀+r) ×ˢ ((↑) '' U : Set ℂ)) ∧
        IsOpen {p : ℝ × ℂ | p.1∈Ioo (s₀-r) (s₀+r) ∧
          ∃ z∈U, (φ p.1 z : ℂ)=p.2} ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (fun (p : ℝ × ℂ) => planeExpression (ψ p.1) p.2)
          {p : ℝ × ℂ | p.1∈Ioo (s₀-r) (s₀+r) ∧ ∃ z∈U, (φ p.1 z : ℂ)=p.2} ∧
        (∀ s∈Ioo (s₀-r) (s₀+r),
          IsOpenEmbedding (fun z : U => φ s z.val) ∧
          (∀ z∈U, ψ s (φ s z)=z) ∧
          (∀ z∈φ s '' U, ψ s z∈U ∧ φ s (ψ s z)=z) ∧
          (∀ g : FreeGroup Bool, ∀ z∈U,
            φ s (sourceHom (2*Real.cosh (s₀/4)) g • z)=
              sourceHom (2*Real.cosh (s/4)) g • φ s z) ∧
          φ s '' K₀ ⊆ interior (CoreCover.coreDomain ((sourcePSLHom (2*Real.cosh (s/4))).range)) ∧
          (∀ x∈Icc (0:ℝ) 1, ∀ h∈Icc a b,
            φ s (firstCuspFrame (2*Real.cosh (s₀/4)) • horizontalCoordinates.symm (x,h))=
              firstCuspFrame (2*Real.cosh (s/4)) • horizontalCoordinates.symm (x,h))) := by
  let f : ℝ → ℝ := fun s => 2*Real.cosh (s/4)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := by dsimp [f];fun_prop
  have hm : MapsTo f (Ioi 0) (Ioi 2) := fun s hs => source_waist_parameter_gt_two s hs
  obtain ⟨hXa,hYa,hPa,hQa,hN⟩ := literal_pair_normal_family_data
  have hX (i j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : ℝ => parabolicA w i j) (Ioi 2) := (hXa i j).of_le le_top
  have hY (i j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : ℝ => parabolicB w i j) (Ioi 2) := (hYa i j).of_le le_top
  have hP (i j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : ℝ => firstCuspFrame w i j) (Ioi 2) := (hPa i j).of_le le_top
  have hQ (i j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : ℝ => secondCuspFrame w i j) (Ioi 2) := (hQa i j).of_le le_top
  have hdisc : ∀ s∈Ioi (0:ℝ),
      DiscreteTopology (pairRepresentation (parabolicA (f s)) (parabolicB (f s))).range := by
    intro s hs
    rw [literal_pair_representation,←twoParabolicSLGroup_eq_range]
    exact (hN (f s) (hm hs)).2.2.2.2.1
  have hfree : ∀ s∈Ioi (0:ℝ),
      IsCancelSMul (pairRepresentation (parabolicA (f s)) (parabolicB (f s))).range ℍ := by
    intro s hs
    rw [literal_pair_representation,←twoParabolicSLGroup_eq_range]
    exact (hN (f s) (hm hs)).2.2.2.2.2
  have hcore' : K₀ ⊆ interior (CoreCover.coreDomain
      (pairEffectiveGroup (parabolicA (f s₀)) (parabolicB (f s₀)))) := by
    rw [literal_pair_effective]
    exact hcore
  have ht := compact_marked_parabolic_pants_transport (Ioi 0) isOpen_Ioi
    (fun s => parabolicA (f s)) (fun s => parabolicB (f s))
    (fun s => firstCuspFrame (f s)) (fun s => secondCuspFrame (f s))
    (fun i j => (hX i j).comp hf.contDiffOn hm)
    (fun i j => (hY i j).comp hf.contDiffOn hm)
    (fun i j => (hP i j).comp hf.contDiffOn hm)
    (fun i j => (hQ i j).comp hf.contDiffOn hm)
    (fun s hs => (hN (f s) (hm hs)).1)
    (fun s hs => (hN (f s) (hm hs)).2.1)
    (fun s hs => (hN (f s) (hm hs)).2.2.1)
    (fun s hs => by rw [literal_pair_representation]; exact (hN (f s) (hm hs)).2.2.2.1)
    hdisc hfree s₀ hs₀ K K₀ hK hK₀ hcore' a b ha hab
  simpa only [literal_pair_representation,literal_pair_effective] using ht

end WP.V5.Stage1.MarkedQuotientTransport
