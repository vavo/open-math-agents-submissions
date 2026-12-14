import OMAReductions.R_mo_382335_R1_H1_R1
import Mathlib.Tactic.Ring

open OMA.S_mo_382335

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_mo_382335_R1_H1_R1.H2 := by
  intro x0 x1 x2
  have hV : List.range 3 = [0,1,2] := rfl
  have h0 : neighbors [(0,1),(0,2)] 0 = [1,2] := rfl
  have h1 : neighbors [(0,1),(0,2)] 1 = [0] := rfl
  have h2 : neighbors [(0,1),(0,2)] 2 = [0] := rfl
  simp [spinorIG, spinorIGHom, allEdgeAssignments, omegaProd, omegaForm, fullTensorHom,
    vertexTensorHom, hV, h0, h1, h2, perms, insertEverywhere, spinorHom, vec3]
  ring
