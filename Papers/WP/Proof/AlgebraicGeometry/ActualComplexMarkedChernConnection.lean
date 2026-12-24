import Papers.WP.Proof.AlgebraicGeometry.ActualComplexHermitianChernConnection

/-! Holomorphicity of the actual marked frame changes and the connection
in the real de Rham coordinates obtained from their Hermitian norms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}

variable {Y : ι → Family g n}

namespace Pieces

variable {P : Pieces Y d}

variable (R : P.Pairs)

def changeMap : OpenSmoothChartMap (realDiagram R) (diagram R) where
  onIndex := id
  onArrow := id
  onChart _ := complexify d
  mapsChart _ _ hz := hz
  smooth _ := (complexify d).contDiff.contDiffOn
  source_eq _ := rfl
  target_eq _ := rfl
  mapsOverlap _ _ hz := hz
  commutes _ _ _ := ((complexify d).apply_symm_apply _).symm

variable [∀ i, LocallyOfFiniteType (Y i).ground]

abbrev line (k : Fin n) := (marked R).line k (frames R k)

theorem change_holomorphic (k : Fin n) (a : Arrow R) :
    AnalyticOnNhd ℂ ((line R k).changeFrame a) ((diagram R).overlap a) := by
  intro x hx
  have h := (show RegularNear _ x from a.branch.regular x hx).self_of_nhds
    ((marked R).transition k (frames R k) a).val
  apply h.congr
  filter_upwards [a.branch.change.open_source.mem_nhds hx] with y hy
  exact ((marked R).changeFrame_eq k (frames R k) a hy).symm

theorem change_real (k : Fin n) :
    (changeMap R).pullbackLineFrames (line R k) =
      (realMarked R).line k (realFrames R k) := by
  suffices h : ((changeMap R).pullbackLineFrames (line R k)).changeFrame =
      ((realMarked R).line k (realFrames R k)).changeFrame by
    have ext {C : OpenSmoothChartArrows (Index Y) (Arrow R) (RealModel d)}
        (L M : OpenComplexLineFrames C) (e : L.changeFrame = M.changeFrame) : L = M := by
      cases L
      cases M
      congr
    exact ext _ _ h
  funext a x
  change (line R k).changeFrame a (complexify d x) =
    ((realMarked R).line k (realFrames R k)).changeFrame a x
  by_cases hx : x ∈ (realDiagram R).overlap a
  · exact ((marked R).changeFrame_eq k (frames R k) a
      (x := complexify d x) hx).trans
      ((realMarked R).changeFrame_eq k (realFrames R k) a hx).symm
  · have hx' : complexify d x ∉ (diagram R).overlap a := hx
    simp only [line, MarkedComplexCharts.line, complexRegularValue, dite_eq_right hx',
      dite_eq_right hx]

def chern (k : Fin n) (m : Hermitian.Metric (line R k)) :
    OpenComplexLineConnection (realDiagram R) ((realMarked R).line k (realFrames R k)) := by
  rw [← change_real]
  exact (changeMap R).pullbackLineConnection (m.connection (fun a => a.branch.analytic)
    (change_holomorphic R k))

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
