# Last high values on Collatz paths

Weights on the last high odd integers and the small-orbit estimates.
The pressure calculation ends at `D37GrantSealed`. The small terminal
inputs are treated in `D37LowFloor`. The seventeen-trit tables support the
power estimate and an inverse construction with bounded duration.

The integer proposals in `Grant/pages` store mantissas and shifts.
Lake runs `witness/produce.py` to generate the power witnesses.
All inequalities on the decoded values are proved in Lean.

This is a proof library for *Counting fast Collatz trajectories in an open interval*. See the [theorem and build instructions](https://github.com/anotb/collatz-density-local/tree/release/54604).

This library uses the [common estimates](https://github.com/anotb/collatz-density-foundation/tree/b14a241be34ab9e6a268d5033f3924760f447c22).
