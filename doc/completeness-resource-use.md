# Resource use of the completeness work on CompCert 3.17

This file records the tokens and the agent hours used by the work of this branch: the specification of completeness, the completeness proofs, the changes of the compiler and their tests. A workflow of agents wrote the specification; one coordinating session and its agents did the rest. Both are counted.

Tokens are summed from the usage that each request to a model reports. The run time of an agent is the time from its first to its last recorded step. The agent hours of a group of agents are the sum of their run times.

The first table gives the tokens by model. Each row is one model. The columns are the number of requests and the four token counts that a request reports: input outside the cache, input written to the cache, input read from the cache, and output. Claude Fable 5.2 ran the coordinating session, the proof agents and the code agents. Claude Fable 5.1 ran the reading, planning and review agents.

| model | requests | input | cache write | cache read | output |
|---|---|---|---|---|---|
| Claude Fable 5.2 | 15,624 | 31,922 | 273,543,009 | 4,391,707,885 | 29,040,660 |
| Claude Fable 5.1 | 3,688 | 107,336 | 94,344,639 | 632,176,715 | 17,067,477 |
| total | 19,312 | 139,258 | 367,887,648 | 5,023,884,600 | 46,108,137 |

The four counts of the total row add up to 5.44 billion tokens.

The second table gives the agent hours. Each row is one kind of agent, with the number of agents of that kind and the sum of their run times in hours.

| kind of agent | agents | agent hours |
|---|---|---|
| proof agents | 138 | 66.1 |
| code agents | 54 | 30.1 |
| reading, planning and review agents | 202 | 88.8 |
| total | 394 | 185.0 |
